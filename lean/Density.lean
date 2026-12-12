import Tables

/-! The explicit finite tables are weakly dense in each compact law class. -/
open Filter MeasureTheory Topology Set
open scoped Classical NNReal
noncomputable section
namespace PolygonTests.Grid

theorem PairClose.integrals {η ν : ProbabilityMeasure ℝ} {n : ℕ} {K : ℝ}
    (close : PairClose η ν n K) {f : ℝ → ℝ} {C : ℝ} {L : ℝ≥0}
    (osc : ∀ x y, dist (f x) (f y) ≤ C) (lip : LipschitzWith L f) (hk : 0 < K) :
    dist (∫ x, f x ∂(η : Measure ℝ)) (∫ x, f x ∂(ν : Measure ℝ)) ≤
      L * (1/(K*n)) + 2/(n : ℝ)^2*C := by
  obtain ⟨ρ,h₁,h₂,ord,rare⟩ := close
  let π := (ρ : Measure (ℝ × ℝ))
  let A := {p : ℝ × ℝ | p.1 + 1/(K*n) < p.2}
  have ma : MeasurableSet A :=
    measurableSet_lt (measurable_fst.add_const (1/(K*n))) measurable_snd
  have cp : 0 ≤ C := dist_nonneg.trans (osc 0 0)
  have fm := lip.continuous.measurable
  have int (g : ℝ × ℝ → ℝ) (mg : Measurable g) : Integrable (fun p => f (g p)) π := by
    apply Integrable.of_bound (fm.comp mg).aestronglyMeasurable (C + ‖f 0‖)
    filter_upwards with p
    exact (norm_le_norm_sub_add (f (g p)) (f 0)).trans
      (add_le_add_left (by rw [← dist_eq_norm]; exact osc _ _) _)
  rw [← h₁,← h₂,integral_map measurable_fst.aemeasurable fm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable fm.aestronglyMeasurable,dist_eq_norm,
    ← integral_sub (int _ measurable_fst) (int _ measurable_snd)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have d : 0 ≤ (L : ℝ) * (1/(K*n)) := by positivity
  have b : Integrable (fun p => (L:ℝ)*(1/(K*n)) + A.indicator (fun _ => C) p) π :=
    (integrable_const _).add ((integrable_const _).indicator ma)
  apply (integral_mono_ae ((int _ measurable_fst).sub (int _ measurable_snd)).norm b ?_).trans
  · rw [integral_add (integrable_const _) ((integrable_const _).indicator ma),integral_const,
      probReal_univ,one_smul,integral_indicator_const _ ma,smul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right rare cp) _
  · filter_upwards [ord] with p h
    change ‖f p.1 - f p.2‖ ≤ _
    rw [← dist_eq_norm]
    by_cases mem : p ∈ A
    · rw [indicator_of_mem mem]
      exact (osc _ _).trans (le_add_of_nonneg_left d)
    · rw [indicator_of_notMem mem,add_zero]
      refine (lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h.2)]
      have := le_of_not_gt (show ¬p.1 + 1/(K*n) < p.2 from mem)
      linarith

theorem grids_dense (k : ℕ) (ν : Laws k) :
    Tendsto (fun n => approximate k n ν) atTop (𝓝 ν) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,osc⟩ ⟨L,lip⟩
  let K := (k:ℝ)+3
  have hk : 0 < K := by unfold K; positivity
  have a : Tendsto (fun n : ℕ => 1/(K*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hk)
  have b : Tendsto (fun n : ℕ => 2/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have t := (a.const_mul (L:ℝ)).add (b.mul_const C)
  rw [mul_zero,zero_mul,zero_add] at t
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [t.eventually_lt_const hp,eventually_ge_atTop 1] with n ht hn
  exact ((grids_cover k n hn ν).2.integrals osc lip hk).trans_lt ht

#print axioms grids_dense
end PolygonTests.Grid
