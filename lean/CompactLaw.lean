import Products
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compactness with only the four-draw moment, including the unbounded case. -/
open Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace PolygonTests.Grid

theorem open_mass_limit {ν : ProbabilityMeasure ℝ} {μ : ℕ → ProbabilityMeasure ℝ}
    (conv : Tendsto μ atTop (𝓝 ν)) {U : Set ℝ} (ho : IsOpen U) {r : ℝ}
    (h : ∀ i, (μ i : Measure ℝ).real U ≤ r) : (ν : Measure ℝ).real U ≤ r := by
  have le := ProbabilityMeasure.le_liminf_measure_open_of_tendsto conv ho
  apply ENNReal.toReal_le_of_le_ofReal ((measureReal_nonneg (μ := (μ 0 : Measure ℝ))).trans (h 0))
  apply le.trans
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro a ha
  obtain ⟨n,hn⟩ := ha.exists
  exact hn.trans (by simpa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal (h n))

theorem second_limit {ν : ProbabilityMeasure ℝ} {μ : ℕ → ProbabilityMeasure ℝ}
    (conv : Tendsto μ atTop (𝓝 ν)) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ i, Second (fourDraws (μ i)) fourMin K) : Second (fourDraws ν) fourMin K := by
  let f (x : Fin 4 → ℝ) := fourMin x ^ 2
  have fc : Continuous f := by unfold f fourMin; fun_prop
  have nn : 0 ≤ f := fun x => sq_nonneg _
  have weak := ((continuous_copies (Fin 4)).tendsto ν).comp conv
  have upper : (∫⁻ x, ENNReal.ofReal (f x) ∂fourDraws ν) ≤ ENNReal.ofReal K := by
    apply (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μs := fun i => fourDraws (μ i)) fc nn
      (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak ho)).trans
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro a ha
    obtain ⟨n,hn⟩ := ha.exists
    apply hn.trans
    rw [← ofReal_integral_eq_lintegral_ofReal (f := f) (h n).1 (Eventually.of_forall nn)]
    exact ENNReal.ofReal_le_ofReal (h n).2
  have m := fc.measurable.aestronglyMeasurable (μ := fourDraws ν)
  have hn : 0 ≤ᵐ[fourDraws ν] f := Eventually.of_forall nn
  refine ⟨⟨m,(hasFiniteIntegral_iff_ofReal hn).mpr (upper.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  change (∫ x, f x ∂fourDraws ν) ≤ K
  rw [integral_eq_lintegral_of_nonneg_ae hn m]
  exact ENNReal.toReal_le_of_le_ofReal hk upper

theorem closed_laws {K : ℝ} (hk : 0 ≤ K) : IsClosed (classSet K) := by
  apply IsSeqClosed.isClosed
  intro μ ν h conv
  refine ⟨?_,open_mass_limit conv isOpen_Iio (fun i => (h i).2.1),
    second_limit conv hk (fun i => (h i).2.2)⟩
  have z : (ν : Measure ℝ).real (Set.Iio 0) ≤ 0 := by
    apply open_mass_limit conv isOpen_Iio
    intro i
    apply le_of_eq
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    simpa [Set.Iio,ae_iff] using (h i).1
  have hn := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm z measureReal_nonneg)
  simpa [Set.Iio,ae_iff] using hn

theorem four_tail {ν : ProbabilityMeasure ℝ} {K H : ℝ}
    (h : Second (fourDraws ν) fourMin K) (hp : 0 ≤ H) :
    (ν : Measure ℝ).real (Set.Ioi H) ^ 4 * H^2 ≤ K := by
  let U := Set.univ.pi (fun _ : Fin 4 => Set.Ioi H)
  have m : MeasurableSet U :=
    MeasurableSet.pi (Set.finite_univ.countable) fun _ _ => measurableSet_Ioi
  have eq : (fourDraws ν).real U = (ν : Measure ℝ).real (Set.Ioi H)^4 := by
    have val := Measure.infinitePi_pi (fun _ : Fin 4 => (ν : Measure ℝ))
      (s := Finset.univ) (t := fun _ => Set.Ioi H) (fun _ _ => measurableSet_Ioi)
    simp only [Finset.coe_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at val
    exact (congrArg ENNReal.toReal val).trans (ENNReal.toReal_pow _ _)
  let _ : IsProbabilityMeasure (fourDraws ν) := by unfold fourDraws; infer_instance
  rw [← eq, ← smul_eq_mul, ← integral_indicator_const _ m]
  refine le_trans (integral_mono ((integrable_const _).indicator m) h.1 ?_) h.2
  intro x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
    apply pow_le_pow_left₀ hp
    have he (i) : H ≤ x i := (show H < x i from hx i (Set.mem_univ _)).le
    exact le_min (le_min (le_min (he 0) (he 1)) (he 2)) (he 3)
  · rw [Set.indicator_of_notMem hx]
    exact sq_nonneg _

theorem tight_laws (K : ℝ) :
    IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ classSet K} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε ep
  by_cases e : ε = ∞
  · exact ⟨∅,isCompact_empty,fun _ _ => e ▸ le_top⟩
  have er := ENNReal.toReal_pos ep.ne' e
  obtain ⟨H,h₁,h₂⟩ := exists_gt (max 1 (K / ε.toReal^4)) |>.imp
    (fun _ h => max_lt_iff.mp h)
  have hp : 0 < H := by linarith
  refine ⟨Set.Icc 0 H,isCompact_Icc,?_⟩
  rintro _ ⟨ν,h,rfl⟩
  have eq : (ν : Measure ℝ) (Set.Icc 0 H)ᶜ = (ν : Measure ℝ) (Set.Ioi H) := by
    apply measure_congr
    filter_upwards [h.1] with x hx
    simp [hx]
  rw [eq,← ENNReal.toReal_le_toReal (measure_ne_top _ _) e]
  apply (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg er.le (by decide : 4 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show 0 < H^2 by positivity)
  refine (four_tail h.2.2 hp.le).trans ?_
  have hm := (div_lt_iff₀ (show 0 < ε.toReal^4 by positivity)).mp h₂
  rw [mul_comm]
  exact hm.le.trans (mul_le_mul_of_nonneg_right (by nlinarith : H ≤ H^2) (by positivity))

theorem compact_laws {K : ℝ} (hk : 0 ≤ K) : IsCompact (classSet K) := by
  have compact := isCompact_closure_of_isTightMeasureSet (S := classSet K) (tight_laws K)
  rwa [(closed_laws hk).closure_eq] at compact

theorem lawsCompact (k : ℕ) : CompactSpace (Laws k) :=
  isCompact_iff_compactSpace.mp (compact_laws (by positivity))

#print axioms compact_laws
end PolygonTests.Grid
