import Short

/-! Two finite tests for a proposed gauge and continuity of the time constant. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

def Invariant (M : V → V → ℝ) := ∀ x y v, M (x-v) (y-v) = M x y

/-- The classical shape theorem at the origin with its norm consequences.
No statement about continuity, approximation, or inverse problems is here. -/
def ClassicalShape : Prop :=
  ∀ ν : ProbabilityMeasure ℝ, admissible ν →
    ∃ M c, Gauge M c ∧ Invariant M ∧ ShapeAtZero (city ν) weights M

structure Limits (k : ℕ) where
  M : Laws k → V → V → ℝ
  c : Laws k → ℝ
  norm : ∀ ν, Gauge (M ν) (c ν)
  inv : ∀ ν, Invariant (M ν)
  shape : ∀ ν, ShapeAtZero (city ν.val) weights (M ν)

def ClassicalShape.limits (h : ClassicalShape) (k : ℕ) : Limits k := by
  choose M c g i s using fun ν : Laws k => h ν.val ((exhaustion ν.val).mpr ⟨k,ν.property⟩)
  exact ⟨M,c,g,i,s⟩

def Clear {k : ℕ} (ν : Laws k) (G : V → V → ℝ) (r : ℕ) :=
  ∃ L : ℕ, 0 < L ∧ (city ν.val : Measure Env).real (finiteEvent (scaleDown r G) r L) <
    (1/(4*(D r:ℝ)))^(r*D r)

theorem clear_iff {k : ℕ} (ν : Laws k) (G : V → V → ℝ) (r : ℕ) :
    Clear ν G r ↔ ∃ L : ℕ, 0 < L ∧
      (city ν.val : Measure Env).real (fastSet (scaleDown r G) r L) <
        (1/(4*(D r:ℝ)))^(r*D r) := by
  unfold Clear
  apply exists_congr
  intro L
  apply and_congr_right
  intro hp
  have eq : finiteEvent (scaleDown r G) r L =ᵐ[(city ν.val : Measure Env)]
      fastSet (scaleDown r G) r L := by
    filter_upwards [city_pos ν] with x nn
    exact (finite_iff hp nn).symm
  rw [measureReal_congr eq]

theorem clear_open (k : ℕ) (G : V → V → ℝ) (r : ℕ) : IsOpen {ν : Laws k | Clear ν G r} := by
  apply isOpen_iff_mem_nhds.mpr
  intro ν h
  obtain ⟨L,hL,low⟩ := (clear_iff ν G r).mp h
  have op := stable_lower _ (metropolis_weak k) (city_pos (k := k)) (scaleDown r G) r hL
    (show (0:ℝ) < (1/(4*(D r:ℝ)))^(r*D r) by unfold D; positivity)
  filter_upwards [op.mem_nhds (x := ν) low] with η hη
  exact (clear_iff _ _ _).mpr ⟨L,hL,hη⟩

variable {k : ℕ} (I : Limits k)

theorem Limits.clear {G : V → V → ℝ} {d : ℝ} (g : Gauge G d) (inv : Invariant G)
    (ν : Laws k) (h : ∀ z, G 0 z ≤ I.M ν 0 z) {r : ℕ} (hr : 10 ≤ r) : Clear ν G r := by
  apply (clear_iff ν G r).mpr
  exact (box_iff (city_indep ν.val) measurable_weights (fun e f =>
    (city_marginal ν.val e).trans (city_marginal ν.val f).symm) (city_pos ν)
    (I.shape ν) (I.norm ν) (I.inv ν) g inv).mp h r hr

theorem Limits.lower {G : V → V → ℝ} {d : ℝ} (g : Gauge G d) (inv : Invariant G)
    {ν : Laws k} {r : ℕ} (hr : 10 ≤ r) (ok : Clear ν G r) (z : V) :
    Catalogue.shrink r * G 0 z ≤ I.M ν 0 z := by
  obtain ⟨L,hL,low⟩ := (clear_iff _ _ _).mp ok
  have tr : Invariant (scaleDown r G) := by
    intro x y v
    unfold scaleDown
    rw [inv]
  have rate := one_box_lower (city_indep ν.val) measurable_weights (fun e f =>
    (city_marginal ν.val e).trans (city_marginal ν.val f).symm) (city_pos ν)
    (smaller_gauge hr g) tr (by omega) hL low.le z (shape_ray (I.shape ν) (I.norm ν) z)
  refine le_trans ?_ rate
  unfold scaleDown Catalogue.shrink
  rw [← mul_assoc]
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  apply mul_le_mul_of_nonneg_right _ ((mul_nonneg g.pos.le (Nat.cast_nonneg _)).trans (g.lower _ _))
  field_simp
  linarith

theorem Limits.continuous (z : V) : Continuous (fun ν => I.M ν 0 z) := by
  refine continuous_iff_continuousAt.mpr fun ν => tendsto_order.mpr ⟨?_,?_⟩
  · intro t ht
    have lt : t < 1 * I.M ν 0 z := by simpa using ht
    obtain ⟨r,hr,small⟩ := ((eventually_ge_atTop 10).and
      ((Catalogue.shrink_limit.mul_const (I.M ν 0 z)).eventually_const_lt lt)).exists
    have e := I.clear (I.norm ν) (I.inv ν) ν (fun _ => le_rfl) hr
    filter_upwards [(clear_open k (I.M ν) r).mem_nhds e] with η he
    exact small.trans_le (I.lower (I.norm ν) (I.inv ν) hr he z)
  · intro t ht
    have e := (short_iff ν (I.shape ν) (I.norm ν) z t).mpr ht
    filter_upwards [(short_open k z t).mem_nhds e] with η he
    exact (short_iff η (I.shape η) (I.norm η) z t).mp he

#print axioms Limits.continuous
end PolygonTests.Grid
