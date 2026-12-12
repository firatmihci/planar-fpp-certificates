import Transfer
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Continuity of a finite-box mean under weak convergence on environments.
The bound uses only a uniform second moment of the shortest time. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology
noncomputable section
namespace PolygonTests.Grid

def clip (b : Box) (t : ℝ) (ht : 0 < t) : BoundedContinuousFunction Env ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨(fun x => min t (max (b.time x) 0)),
      continuous_const.min (b.time_cont.max continuous_const)⟩ t (by
    intro x y
    rw [Real.dist_eq,abs_le]
    change -t ≤ min t (max (b.time x) 0) - min t (max (b.time y) 0) ∧
      min t (max (b.time x) 0) - min t (max (b.time y) 0) ≤ t
    have bound (u : Env) : 0 ≤ min t (max (b.time u) 0) :=
      le_min ht.le (le_max_right _ _)
    constructor <;> linarith [bound x,bound y,min_le_left t (max (b.time x) 0),
      min_le_left t (max (b.time y) 0)])

theorem clip_error (b : Box) {ν : Measure Env} [IsProbabilityMeasure ν] {B t : ℝ}
    (ht : 0 < t) (nn : ∀ᵐ x ∂ν, ∀ e, 0 ≤ x e) (sq : Second ν b.time B) :
    dist (∫ x, b.time x ∂ν) (∫ x, clip b t ht x ∂ν) ≤ B/t := by
  have orig := sq.first b.time_cont.measurable
  have trunc := (clip b t ht).integrable ν
  have low : (∫ x, clip b t ht x ∂ν) ≤ ∫ x, b.time x ∂ν := by
    apply integral_mono_ae trunc orig
    filter_upwards [nn] with x h
    change min t (max (b.time x) 0) ≤ b.time x
    rw [max_eq_left (b.time_nn h)]
    exact min_le_right _ _
  have high : (∫ x, b.time x ∂ν) ≤ ∫ x, clip b t ht x + (b.time x)^2 / t ∂ν := by
    apply integral_mono_ae orig (trunc.add (sq.1.div_const t))
    filter_upwards [nn] with x h
    change b.time x ≤ min t (max (b.time x) 0) + b.time x ^2 / t
    rw [max_eq_left (b.time_nn h)]
    rcases le_total (b.time x) t with l|l
    · rw [min_eq_right l]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_left l]
      apply le_trans _ (le_add_of_nonneg_left ht.le)
      rw [le_div_iff₀ ht]
      nlinarith
  rw [integral_add trunc (sq.1.div_const t),integral_div] at high
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr low)]
  linarith [div_le_div_of_nonneg_right sq.2 ht.le]

theorem continuous_box_mean {Law : Type} [TopologicalSpace Law]
    (b : Box) (env : Law → ProbabilityMeasure Env) (weak : Continuous env)
    (nn : ∀ ν, ∀ᵐ x ∂(env ν : Measure Env), ∀ e, 0 ≤ x e)
    {B : ℝ} (bound : ∀ ν, Second (env ν) b.time B) :
    Continuous (fun ν => ∫ x, b.time x ∂(env ν : Measure Env)) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,ep,sub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨t,ht⟩ := exists_gt (max 0 (B/ε))
  have tp := lt_of_le_of_lt (le_max_left _ _) ht
  have budget : B/t < ε := by
    apply (div_lt_iff₀ tp).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ ep).mp ((le_max_right _ _).trans_lt ht)
  refine ⟨_,(ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (clip b t tp)).comp weak, fun ν => sub ?_⟩
  exact lt_of_le_of_lt (clip_error b tp (nn ν) (bound ν)) budget

#print axioms continuous_box_mean
end PolygonTests.Grid
