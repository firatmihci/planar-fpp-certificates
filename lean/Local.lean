import Grid

open Filter MeasureTheory ProbabilityTheory Finset
namespace PolygonTests.Grid

variable {Ω : Type}
def adjacent (x y : V) : Prop := (x.1-y.1).natAbs + (x.2-y.2).natAbs = 1
def route (p : ℕ → V) (N : ℕ) := ∀ j < N, adjacent (p j) (p (j+1))

def allowed (r L : ℕ) (z : V) {n : ℕ} (q : Fin (n+1) → V) : Prop :=
  block L (q 0) = z ∧ δ (q 0) (q (Fin.last n)) = r*L ∧
  (∀ j, block L (q j) ∈ moves r z) ∧
  ∀ j : Fin n, adjacent (q j.castSucc) (q j.succ)

/-- Paths stay in the union of the (2r+1)^2 cells around z, exactly W(z).
A countable union over finite paths makes measurability transparent. -/
def fast (X : Edge → Ω → ℝ) (g : V → V → ℝ) (r L : ℕ) (z : V) : Set Ω :=
  ⋃ (n : ℕ) (q : Fin (n+1) → V) (_ : allowed r L z q),
    {ω | ∑ j : Fin n, X (edge (q j.castSucc) (q j.succ)) ω ≤ g (q 0) (q (Fin.last n))}

theorem uses_union {ι : Sort*} [Countable ι] {X : Edge → Ω → ℝ}
    {s : Set Edge} {A : ι → Set Ω} (h : ∀ i, Uses X s (A i)) : Uses X s (⋃ i, A i) := by
  choose B hm he using h
  exact ⟨⋃ i, B i, MeasurableSet.iUnion hm, by simp only [he, Set.preimage_iUnion]⟩

theorem fast_uses (X : Edge → Ω → ℝ) (g : V → V → ℝ) (r L : ℕ) (z : V) :
    Uses X (region r L z) (fast X g r L z) := by
  unfold fast
  refine uses_union fun n => uses_union fun q => uses_union fun h => ?_
  have mem (j : Fin n) : edge (q j.castSucc) (q j.succ) ∈ region r L z := by
    unfold edge
    split
    · exact h.2.2.1 j.castSucc
    · exact h.2.2.1 j.succ
  let e : Fin n → region r L z := fun j => ⟨_,mem j⟩
  refine ⟨{x | ∑ j : Fin n, x (e j) ≤ g (q 0) (q (Fin.last n))},?_,rfl⟩
  exact measurableSet_le (Finset.measurable_fun_sum _
      (fun j _ => measurable_pi_apply (e j))) measurable_const

theorem fast_product [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Edge → Ω → ℝ} (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (g : V → V → ℝ) (r L : ℕ) : ColorProduct μ (fast X g r L) (color r) :=
  product_of_disjoint hi hm (fast_uses X g r L) regions_disjoint

noncomputable def elapsed (X : Edge → Ω → ℝ) (ω : Ω) (p : ℕ → V) (n : ℕ) :=
  ∑ j ∈ range n, X (edge (p j) (p (j+1))) ω

theorem good_segment {X : Edge → Ω → ℝ} {g : V → V → ℝ} {ω : Ω}
    {r L i b N : ℕ} (hL : 0 < L) {p : ℕ → V} (hp : route p N)
    (ib : i < b) (bn : b ≤ N) (hit : δ (p i) (p b) = r*L)
    (inside : ∀ j, i ≤ j → j < b → δ (p i) (p j) < r*L)
    (ok : ω ∉ fast X g r L (block L (p i))) :
    g (p i) (p b) ≤ elapsed X ω p b - elapsed X ω p i := by
  let q : Fin (b-i+1) → V := fun j => p (i+j.val)
  have left : q 0 = p i := by simp [q]
  have right : q (Fin.last (b-i)) = p b := by simp [q,Nat.add_sub_of_le ib.le]
  have valid : allowed r L (block L (p i)) q := by
    refine ⟨by rw [left],by rw [left,right,hit],?_,?_⟩
    · intro j
      apply reachable hL
      change δ (p i) (p (i+j.val)) ≤ r * L
      by_cases e : i+j.val = b
      · rw [e,hit]
      · exact (inside _ (by omega) (by omega)).le
    · intro j
      exact hp (i+j.val) (by omega)
  by_contra! low
  apply ok
  refine Set.mem_iUnion.mpr ⟨b-i,Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨valid,?_⟩⟩⟩
  change ∑ j : Fin (b-i), X (edge (q j.castSucc) (q j.succ)) ω ≤ g (q 0) (q (Fin.last (b-i)))
  rw [left,right]
  unfold elapsed at low
  rw [← sum_Ico_eq_sub _ ib.le, sum_Ico_eq_sum_range, Finset.sum_range] at low
  exact low.le

#print axioms fast_product
#print axioms good_segment
end PolygonTests.Grid
