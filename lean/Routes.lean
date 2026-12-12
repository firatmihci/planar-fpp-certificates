import Ray

/-! Finite families of walks and bounded continuous costs. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

def trim (H : ℕ) (v : ℝ) := min (H:ℝ) (max 0 v)
theorem trim_cont (H : ℕ) : Continuous (trim H) :=
  continuous_const.min (continuous_const.max continuous_id)
theorem trim_bound (H : ℕ) (v : ℝ) : ‖trim H v‖ ≤ (H:ℝ) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ trim H v from
    le_min (Nat.cast_nonneg _) (le_max_left _ _))]
  exact min_le_left _ _

variable {z : V}

def walkMin (p : code z) (S : Finset (code z)) (x : Env) :=
  (insert p S).inf' (insert_nonempty _ _) fun q => codeCost weights q x

theorem walkMin_cont (p : code z) (S : Finset (code z)) : Continuous (walkMin p S) := by
  apply Continuous.finset_inf'_apply (f := fun (q : code z) x => codeCost weights q x)
  intro q _
  exact continuous_finsetSum _ (fun _ _ => continuous_apply _)

theorem walkMin_ge (p : code z) (S : Finset (code z)) {x : Env} (nn : ∀ e, 0 ≤ x e) :
    timeTo z x ≤ walkMin p S x :=
  le_inf' _ _ (fun q _ => time_bound nn q)

theorem walkMin_limit (p : code z) {x : Env} (nn : ∀ e, 0 ≤ x e) :
    Tendsto (fun S => walkMin p S x) atTop (𝓝 (timeTo z x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun S => ha.trans_le (walkMin_ge p S nn)
  · intro a ha
    rw [timeTo,passage_eq] at ha
    obtain ⟨q,hq⟩ := exists_lt_of_ciInf_lt ha
    filter_upwards [eventually_ge_atTop ({q} : Finset (code z))] with S hs
    exact lt_of_le_of_lt (inf'_le _ (mem_insert_of_mem (hs (mem_singleton_self q)))) hq

def tested {z : V} (m H : ℕ) (p : code z) (S : Finset (code z)) :
    BoundedContinuousFunction Env ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => trim H (walkMin p S x / m),
      (trim_cont H).comp ((walkMin_cont p S).div_const _)⟩ (2*H) (by
       intro x y
       rw [dist_eq_norm,two_mul]
       exact (norm_sub_le _ _).trans (add_le_add (trim_bound _ _) (trim_bound _ _)))

theorem tested_limit {k : ℕ} (ν : Laws k) (z : V) (m H : ℕ) (p : code (m • z)) :
    Tendsto (fun S => ∫ x, tested m H p S x ∂(city ν.val : Measure Env)) atTop
      (𝓝 (∫ x, trim H (per z m x) ∂(city ν.val : Measure Env))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (H:ℝ))
  · exact Eventually.of_forall fun S => (tested m H p S).continuous.measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun S => Eventually.of_forall fun x => trim_bound H _
  · exact integrable_const _
  · filter_upwards [city_pos ν] with x nn
    exact ((trim_cont H).tendsto _).comp ((walkMin_limit p nn).div_const _)

theorem ray_trim_limit {k : ℕ} {ν : Laws k} {M : V → V → ℝ} {d : ℝ}
    (shape : ShapeAtZero (city ν.val) weights M) (norm : Gauge M d) (z : V) (H : ℕ) :
    Tendsto (fun m => ∫ x, trim H (per z m x) ∂(city ν.val : Measure Env))
      atTop (𝓝 (trim H (M 0 z))) := by
  have tend : ∀ᵐ x ∂(city ν.val : Measure Env), Tendsto (fun m => trim H (per z m x))
      atTop (𝓝 (trim H (M 0 z))) := by
    filter_upwards [shape_ray shape norm z] with x h
    exact ((trim_cont H).tendsto _).comp h
  have t := tendsto_integral_of_dominated_convergence (fun _ => (H : ℝ))
    (fun m => ((trim_cont H).measurable.comp (per_meas z m)).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall (fun x => trim_bound H _)) tend
  rwa [integral_const,probReal_univ,one_smul] at t

theorem shape_le_mean {k : ℕ} {ν : Laws k} {M : V → V → ℝ} {d : ℝ}
    (shape : ShapeAtZero (city ν.val) weights M) (norm : Gauge M d) (z : V) :
    M 0 z ≤ ∫ x, timeTo z x ∂(city ν.val : Measure Env) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (M 0 z)
  have tp := (mul_nonneg norm.pos.le (Nat.cast_nonneg _)).trans (norm.lower 0 z)
  have t := ray_trim_limit (ν := ν) shape norm z H
  rw [show trim H (M 0 z) = M 0 z by simp [trim,tp,hH.le]] at t
  apply le_of_tendsto t
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨_,_,b⟩ := time_second k z
  have int := (ray_second ν (b ν) m hm).first (per_meas z m)
  have tr : Integrable (fun x => trim H (per z m x)) (city ν.val) :=
    Integrable.of_bound ((trim_cont H).measurable.comp (per_meas z m)).aestronglyMeasurable
      (H:ℝ) (Eventually.of_forall (fun _ => trim_bound H _))
  refine le_trans (integral_mono_ae tr int ?_) (average_le ν z m hm)
  filter_upwards [city_pos ν] with x nn
  have hp : 0 ≤ per z m x := div_nonneg (time_nn nn _) (Nat.cast_nonneg _)
  exact (min_le_right _ _).trans (max_le hp le_rfl)

#print axioms shape_le_mean
end PolygonTests.Grid
