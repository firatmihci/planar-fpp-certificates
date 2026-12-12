import UnitBall

/-! Boundary of the formal argument: the classical Cox--Durrett shape
inclusions at lattice points, with the usual square-symmetric norm. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace PolygonTests.Grid

structure SquareNorm (F : Plane → ℝ) : Prop where
  radialLaw : radial F
  positive : 0 < F (1,0)
  axis : ∀ x : ℝ, F (x,0) = |x| * F (1,0)
  swap : ∀ x y, F (x,y) = F (y,x)
  reflect : ∀ x y, F (x,-y) = F (x,y)
  triangle : ∀ x y : Plane, F (x+y) ≤ F x + F y

def LargeBalls (ν : ProbabilityMeasure ℝ) (F : Plane → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ᵐ x ∂(city ν : Measure Env), ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ t : ℝ, t₀ ≤ t → ∀ z : V,
      (F (lattice z) ≤ (1-a)*t → timeTo z x ≤ t) ∧
      (timeTo z x ≤ t → F (lattice z) ≤ (1+a)*t)

def CoxDurrett : Prop :=
  ∀ ν : ProbabilityMeasure ℝ, admissible ν → ∃ F, SquareNorm F ∧ LargeBalls ν F

variable {F : Plane → ℝ}

theorem SquareNorm.gauge (q : SquareNorm F) : Gauge (onGrid F) (F (1,0)) := by
  let c := F (1,0)
  have cp : 0 < c := q.positive
  have lb (x y : ℝ) : |x| * c ≤ F (x,y) := by
    have a := q.triangle (x,y) (x,-y)
    have e : (x,y) + ((x,-y):Plane) = (2*x,0) := by ext <;> simp; ring
    rw [e,q.reflect,q.axis,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at a
    unfold c
    linarith
  have norm (x y : ℝ) :
      c * max |x| |y| ≤ F (x,y) ∧ F (x,y) ≤ 2*c*max |x| |y| := by
    constructor
    · rw [mul_max_of_nonneg _ _ cp.le,mul_comm c,mul_comm c]
      exact max_le (lb _ _) ((lb y x).trans_eq (q.swap _ _))
    · have h := q.triangle (x,0) (0,y)
      rw [show (x,0) + ((0,y):Plane) = (x,y) by ext <;> simp,q.swap 0 y,q.axis x,q.axis y] at h
      have u := mul_le_mul_of_nonneg_left (le_max_left |x| |y|) cp.le
      have v := mul_le_mul_of_nonneg_left (le_max_right |x| |y|) cp.le
      unfold c at *
      linarith
  have eq (x y : V) : (δ x y : ℝ) = max |(lattice (y-x)).1| |(lattice (y-x)).2| := by
    simp only [δ,Nat.cast_max,cast_abs_int,lattice,Prod.fst_sub,Prod.snd_sub,
      Int.cast_sub,abs_sub_comm]
  refine ⟨cp,?_,?_,?_,?_⟩
  · intro x y z
    have sum : lattice (z-x) = lattice (y-x) + lattice (z-y) := by
      ext <;> simp [lattice]
    unfold onGrid
    rw [sum]
    exact q.triangle _ _
  · intro x y
    rw [eq]
    exact (norm _ _).1
  · intro x y
    rw [eq]
    exact (norm _ _).2
  · intro n z
    simp only [onGrid,sub_zero,lattice,Prod.smul_fst,Prod.smul_snd]
    simp only [nsmul_eq_mul,
      Int.cast_mul,Int.cast_natCast]
    rcases Nat.eq_zero_or_pos n with e|p
    · simp [e,q.axis 0]
    exact q.radialLaw.2 n (by exact_mod_cast p) (lattice z)

theorem LargeBalls.origin {ν : ProbabilityMeasure ℝ} (h : LargeBalls ν F)
    (nn : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t) (q : SquareNorm F) :
    ShapeAtZero (city ν) weights (onGrid F) := by
  intro ε ep
  let c := F (1,0)
  let a := min (1/2 : ℝ) (ε/(4*c))
  have cp : 0 < c := q.positive
  have ap : 0 < a := by unfold a; positivity
  have ah : a ≤ 1/2 := min_le_left _ _
  have ac : a*(4*c) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [h a ap (by linarith),city_nn nn] with x obs pos
  obtain ⟨T,tp,inc⟩ := obs
  obtain ⟨k,hk⟩ := exists_nat_gt (2*T)
  refine ⟨k,fun z => ?_⟩
  let D := (δ 0 z : ℝ)
  let v := F (lattice z)
  have dn : 0 ≤ D := Nat.cast_nonneg _
  have m : v ≤ 2*c*D := by simpa [onGrid] using q.gauge.upper 0 z
  have e : 2*(a*v) ≤ ε*D := by
    nlinarith [mul_le_mul_of_nonneg_left m ap.le,mul_le_mul_of_nonneg_right ac dn]
  have en := mul_nonneg ep.le dn
  have hi : timeTo z x ≤ max T (v + ε*D) := by
    apply (inc _ (le_max_left T (v+ε*D)) z).1
    have u := mul_le_mul_of_nonneg_left (le_max_right T (v+ε*D)) (by linarith : 0 ≤ 1-a)
    change v ≤ _
    nlinarith [mul_le_mul_of_nonneg_right ah en]
  have lo : v ≤ (1+a)*max T (timeTo z x) :=
    (inc _ (le_max_left _ _) z).2 (le_max_right _ _)
  have vn : 0 ≤ v := by
    have := q.gauge.lower 0 z
    simp only [onGrid, sub_zero] at this
    exact (mul_nonneg cp.le dn).trans this
  simp only [onGrid,sub_zero]
  change |timeTo z x - v| ≤ ε*D + k
  rw [abs_le]
  constructor
  · have xp := time_nn pos z
    rcases le_total T (timeTo z x) with h₁|h₁
    · rw [max_eq_right h₁] at lo
      rcases le_total (timeTo z x) v with l|l
      · nlinarith [mul_le_mul_of_nonneg_left l ap.le]
      · linarith
    · rw [max_eq_left h₁] at lo
      nlinarith [mul_le_mul_of_nonneg_right ah tp.le]
  · exact sub_le_iff_le_add.mpr (hi.trans (max_le (by linarith) (by linarith)))

theorem CoxDurrett.input (h : CoxDurrett) : FPPShape := by
  intro ν adm
  obtain ⟨F,q,b⟩ := h ν adm
  exact ⟨F,q.radialLaw,q.gauge,b.origin adm.1 q⟩

theorem planar_classification (shape : CoxDurrett) (C : Set Plane) :
    limitShape C ↔ test C :=
  classification shape.input C

#print axioms planar_classification
end PolygonTests.Grid
