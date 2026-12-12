import Std

/-!
Extraction of the segments in Lemma 2 for any finite walk indexed by 0,...,N.
`cell i` is the label of the cell containing vertex i. `d i j` is the integer
sup distance between vertices i and j. Only the diagonal and upper unit-step
inequalities are needed. The inductive predicate records the jump to a last
visit, a first exit at precisely the threshold, and the terminal remainder.
-/
namespace PolygonTests

private theorem firstTrue (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  by_cases h : ∃ j, j < n ∧ P j
  · obtain ⟨j,hj,hp⟩ := h
    obtain ⟨i,hi,hit,early⟩ := firstTrue P j hp
    exact ⟨i, by omega, hit, early⟩
  · exact ⟨n, Nat.le_refl _, hn, fun j hj hp => h ⟨j,hj,hp⟩⟩
termination_by n

private theorem lastTrue (P : Nat → Prop) (N a : Nat) (ha : a ≤ N) (hp : P a) :
    ∃ i, a ≤ i ∧ i ≤ N ∧ P i ∧ ∀ j, i < j → j ≤ N → ¬ P j := by
  by_cases h : ∃ j, a < j ∧ j ≤ N ∧ P j
  · obtain ⟨j,hj,hN,hp'⟩ := h
    obtain ⟨i,hi,hiN,hit,late⟩ := lastTrue P N j hN hp'
    exact ⟨i, by omega, hiN, hit, late⟩
  · exact ⟨a, Nat.le_refl _, ha, hp, fun j hj hN h' => h ⟨j,hj,hN,h'⟩⟩
termination_by N-a

variable {α : Type} (cell : Nat → α) (d : Nat → Nat → Nat) (N R : Nat)

def Last (a i : Nat) : Prop :=
  a ≤ i ∧ i ≤ N ∧ cell i = cell a ∧ ∀ j, i < j → j ≤ N → cell j ≠ cell a

inductive Trace : Nat → List α → Prop where
  | stop {a i} : Last cell N a i →
      (∀ j, i ≤ j → j ≤ N → d i j < R) → Trace a []
  | step {a i b rest} : Last cell N a i →
      i < b → b ≤ N → d i b = R →
      (∀ j, i ≤ j → j < b → d i j < R) →
      Trace b rest → Trace a (cell a :: rest)

theorem extract (diag : ∀ i, d i i = 0)
    (unitStep : ∀ i j, i ≤ j → j < N → d i (j+1) ≤ d i j + 1)
    (pos : 0 < R) (a : Nat) (ha : a ≤ N) :
    ∃ cells, Trace cell d N R a cells ∧ cells.Nodup ∧
      ∀ c ∈ cells, ∃ j, a ≤ j ∧ j ≤ N ∧ cell j = c := by
  obtain ⟨i,hi,hiN,heq,late⟩ := lastTrue (fun j => cell j = cell a) N a ha rfl
  have last : Last cell N a i := ⟨hi,hiN,heq,late⟩
  by_cases exitFound : ∃ j, i ≤ j ∧ j ≤ N ∧ R ≤ d i j
  · obtain ⟨j,hj⟩ := exitFound
    obtain ⟨b,_,⟨ib,bN,hit⟩,early⟩ :=
      firstTrue (fun t => i ≤ t ∧ t ≤ N ∧ R ≤ d i t) j hj
    have lt : i < b := by
      apply Classical.byContradiction
      intro h
      have eq : b = i := by omega
      rw [eq,diag] at hit
      omega
    have inside : ∀ t, i ≤ t → t < b → d i t < R := by
      intro t ht tb
      exact Nat.lt_of_not_ge (fun h => early t tb ⟨ht,by omega,h⟩)
    have exactHit : d i b = R := by
      have prev := inside (b-1) (by omega) (by omega)
      have step := unitStep i (b-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at step
      omega
    obtain ⟨rest,trace,uniq,occ⟩ := extract diag unitStep pos b bN
    refine ⟨cell a :: rest, .step last lt bN exactHit inside trace, ?_, ?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_,uniq⟩
      intro mem
      obtain ⟨t,bt,tn,same⟩ := occ _ mem
      exact late t (by omega) tn same
    · intro c mem
      rcases List.mem_cons.mp mem with eq | h
      · exact ⟨a,Nat.le_refl _,ha,eq.symm⟩
      · obtain ⟨t,bt,tn,same⟩ := occ c h
        exact ⟨t,by omega,tn,same⟩
  · refine ⟨[],.stop last ?_,by simp,by simp⟩
    exact fun j ij jn => Nat.lt_of_not_ge (fun h => exitFound ⟨j,ij,jn,h⟩)
termination_by N-a

-- If a coordinate changes by at most r*L, its cell index increases by at most r.
-- One can translate the origin by a multiple of L before using this on a finite path.
theorem indexStep (x y L r : Nat) (pos : 0 < L) (h : y ≤ x + r*L) :
    y / L ≤ x / L + r := by
  have bound := Nat.div_le_div_right (c:=L) h
  rwa [Nat.add_mul_div_right x r pos] at bound

#print axioms extract
#print axioms indexStep
end PolygonTests
