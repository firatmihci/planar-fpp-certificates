import Recognition

/-! Passage from lattice values to actual subsets of the real plane.
The unit ball of a norm is the closure of its rational unit points.
A profile is read from the proposed set, with no unknown law in the test. -/
open MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

abbrev Plane := ℝ × ℝ

def point (z : V) (n : ℕ) : Plane := ((z.1 : ℝ)/n,(z.2 : ℝ)/n)

def body (f : V → ℝ) : Set Plane :=
  closure {x | ∃ (z : V) (n : ℕ), 0 < n ∧ f z ≤ n ∧ x = point z n}

def residual (z : V) (n : ℕ) (x : Plane) :=
  max |n * x.1 - z.1| |n * x.2 - z.2|

theorem cast_abs_int (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem residual_eq (z w : V) (n m : ℕ) (hp : 0 < m) :
    (m:ℝ) * residual z n (point w m) = δ (n • w) (m • z) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hp
  have one (a b : ℤ) :
      (m:ℝ)*|n*((a:ℝ)/m) - b| = ((n • a - m • b).natAbs:ℝ) := by
    rw [cast_abs_int,nsmul_eq_mul,nsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast,← abs_of_pos mp,← abs_mul,abs_of_pos mp]
    congr 1
    field_simp
  rw [residual,point,mul_max_of_nonneg _ _ mp.le,δ,Nat.cast_max]
  exact congrArg₂ max (one _ _) (one _ _)

variable {G : V → V → ℝ} {c : ℝ}

theorem rational_mem (g : Gauge G c) (z : V) {n : ℕ} (hn : 0 < n) :
    point z n ∈ body (G 0) ↔ G 0 z ≤ n := by
  refine ⟨?_,fun h => subset_closure ⟨z,n,hn,h,rfl⟩⟩
  have cp := g.pos
  let S := {x : Plane | G 0 z ≤ n + 2*c*residual z n x}
  have closed : IsClosed S := by
    unfold S residual
    exact isClosed_le continuous_const (by fun_prop)
  have sub : body (G 0) ⊆ S := by
    apply closure_minimal _ closed
    rintro _ ⟨w,m,mp,b,rfl⟩
    change G 0 z ≤ n + 2*c*residual z n (point w m)
    apply le_of_mul_le_mul_left _ (by exact_mod_cast mp : (0:ℝ) < m)
    rw [← g.scale,mul_add,← mul_assoc, mul_comm (m:ℝ) (2*c),mul_assoc,
      residual_eq _ _ _ _ mp,mul_comm (m:ℝ) (n:ℝ)]
    refine (g.tri 0 (n • w) (m • z)).trans (add_le_add ?_ (g.upper _ _))
    rw [g.scale]
    exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
  intro h
  have incl := sub h
  have np : (0:ℝ) < n := by exact_mod_cast hn
  simpa [S,residual,point,mul_div_cancel₀ _ np.ne'] using incl

def levels (C : Set Plane) (z : V) : Set ℝ :=
  {a | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ point (m • z) n ∈ C ∧ a = (n:ℝ)/m}

def profile (C : Set Plane) (z : V) := sInf (levels C z)

theorem recover (g : Gauge G c) : profile (body (G 0)) = G 0 := by
  funext z
  have nn := (mul_nonneg g.pos.le (Nat.cast_nonneg _)).trans (g.lower 0 z)
  have approx (ε : ℝ) (ep : 0 < ε) :
      ∃ a ∈ levels (body (G 0)) z, a ≤ G 0 z + ε := by
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt ep
    let m := j+1
    have mp : 0 < m := Nat.succ_pos _
    have mpos : (0:ℝ) < m := by exact_mod_cast mp
    have small : 1/(m:ℝ) < ε := by simpa [m] using hj
    let v := m * G 0 z
    let n := ⌊v⌋₊ + 1
    have np : 0 < n := Nat.succ_pos _
    have left : v ≤ (n:ℝ) := by simpa [n] using (Nat.lt_floor_add_one v).le
    have right : (n:ℝ) ≤ v + 1 := by
      have := Nat.floor_le (show 0 ≤ v from mul_nonneg mpos.le nn)
      simpa [n] using this
    refine ⟨(n:ℝ)/m,⟨m,n,mp,np,(rational_mem g _ np).mpr (by rw [g.scale]; exact left),rfl⟩,?_⟩
    unfold v at right
    rw [div_le_iff₀ mpos]
    linarith [(div_lt_iff₀ mpos).mp small]
  have low : ∀ a ∈ levels (body (G 0)) z, G 0 z ≤ a := by
    rintro _ ⟨m,n,mp,np,mem,rfl⟩
    have b := (rational_mem g _ np).mp mem
    rw [g.scale,mul_comm] at b
    exact (le_div_iff₀ (by exact_mod_cast mp : (0:ℝ) < m)).mpr b
  obtain ⟨a,ha,_⟩ := approx 1 one_pos
  apply le_antisymm _ (le_csInf ⟨a,ha⟩ low)
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨b,hb,bd⟩ := approx ε ep
  exact (csInf_le ⟨G 0 z,low⟩ hb).trans bd

def fromOrigin (f : V → ℝ) (x y : V) := f (y-x)

def occurs (C : Set Plane) : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, admissible ν ∧
    ∃ M c, Gauge M c ∧ Invariant M ∧ ShapeAtZero (city ν) weights M ∧ C = body (M 0)

def meetsTests (C : Set Plane) : Prop :=
  C = body (profile C) ∧ (∃ c, Gauge (fromOrigin (profile C)) c) ∧
    passAll (fromOrigin (profile C))

theorem origin_invariant (f : V → ℝ) : Invariant (fromOrigin f) := by
  intro x y v
  simp [fromOrigin]

theorem plane_test (classicalShape : ClassicalShape) (C : Set Plane) :
    occurs C ↔ meetsTests C := by
  constructor
  · rintro ⟨ν,hν,M,c,g,inv,sh,rfl⟩
    have eq : fromOrigin (M 0) = M := by
      funext x y
      simpa [fromOrigin] using inv x y x
    unfold meetsTests
    rw [recover g,eq]
    exact ⟨rfl,⟨c,g⟩,(recognition classicalShape g inv).mp ⟨ν,hν,M,c,g,sh,rfl⟩⟩
  · rintro ⟨e,⟨d,g⟩,k,h⟩
    let I := classicalShape.limits k
    obtain ⟨ν,eq⟩ := I.reverse g (origin_invariant _) h
    refine ⟨ν.val,(exhaustion ν.val).mpr ⟨k,ν.property⟩,I.M ν,I.c ν,I.norm ν,I.inv ν,
      I.shape ν,?_⟩
    rw [eq]
    rw [show fromOrigin (profile C) 0 = profile C by funext y; simp [fromOrigin]]
    exact e

#print axioms recover
#print axioms plane_test
end PolygonTests.Grid
