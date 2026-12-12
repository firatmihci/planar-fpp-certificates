import CompactLaw
import Mathlib.Probability.CDF

/-! Common-quantile coupling. Everything is defined on the open unit interval
with the restricted Lebesgue measure. Atoms are allowed. -/
open Filter MeasureTheory ProbabilityTheory Topology Set
open scoped Classical ENNReal
noncomputable section
namespace PolygonTests.Grid

def uniformDraw : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure uniformDraw :=
  ⟨by simp [uniformDraw,Real.volume_Ioo]⟩

theorem draw_mem : ∀ᵐ u ∂uniformDraw, u ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem draw_strip {a b : ℝ} (h : a ≤ b) : uniformDraw.real (Ioc a b) ≤ b - a := by
  rw [← Real.volume_real_Ioc_of_le h,measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono
  · simp [Real.volume_Ioc]
  · exact Measure.restrict_le_self _

theorem draw_cdf {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) :
    uniformDraw (Iic x) = ENNReal.ofReal x := by
  rcases hx.eq_or_lt with rfl|l
  · rw [measure_congr (t := Set.univ) (μ := uniformDraw) (s := Iic 1) (by
      filter_upwards [draw_mem] with u hu
      exact iff_of_true hu.2.le (mem_univ _)),measure_univ, ENNReal.ofReal_one]
  · have eq : Iic x ∩ Ioo 0 1 = Ioc 0 x := by
      ext u
      simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt l⟩⟩
    rw [uniformDraw,Measure.restrict_apply measurableSet_Iic,eq,Real.volume_Ioc,sub_zero]

def quant (ν : ProbabilityMeasure ℝ) (u : ℝ) :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {t | u ≤ cdf ν t} else 0

theorem quant_le (ν : ProbabilityMeasure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    quant ν u ≤ x ↔ u ≤ cdf ν x := by
  let S := {t | u ≤ cdf ν t}
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt hu.2).exists
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const hu.1).exists
  have ne : S.Nonempty := ⟨b,hb.le⟩
  have low : BddBelow S := by
    refine ⟨a,fun t ht => ?_⟩
    exact le_of_not_gt fun e => ha.not_ge (le_trans ht (monotone_cdf ν e.le))
  rw [quant,ite_eq_left hu]
  refine ⟨fun h => ?_,fun hx => csInf_le low hx⟩
  apply ge_of_tendsto ((cdf ν).right_continuous x |>.mono Ioi_subset_Ici_self)
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨z,hz,lt⟩ := exists_lt_of_csInf_lt ne (h.trans_lt hy)
  exact le_trans hz (monotone_cdf ν lt.le)

theorem measurable_quant (ν : ProbabilityMeasure ℝ) : Measurable (quant ν) := by
  apply measurable_of_Iic
  intro t
  have eq : quant ν ⁻¹' Iic t =
      (Ioo 0 1 ∩ Iic (cdf ν t)) ∪ ((Ioo 0 1)ᶜ ∩ (fun _ : ℝ => (0:ℝ)) ⁻¹' Iic t) := by
    ext u
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · simp [h,quant_le ν h]
    · simp [h,quant]
  rw [eq]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (measurable_const measurableSet_Iic))

theorem quant_map (ν : ProbabilityMeasure ℝ) : uniformDraw.map (quant ν) = ν := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quant ν) measurableSet_Iic]
  have eq : quant ν ⁻¹' Iic x =ᵐ[uniformDraw] Iic (cdf ν x) := by
    filter_upwards [draw_mem] with u hu
    exact quant_le ν hu x
  rw [measure_congr eq,draw_cdf (cdf_nonneg _ _) (cdf_le_one _ _),ofReal_cdf]

theorem quant_below {ν : ProbabilityMeasure ℝ} {u a : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (h : quant ν u < a) : u ≤ (ν : Measure ℝ).real (Iio a) := by
  have b := (quant_le ν hu _).mp (le_refl (quant ν u))
  rw [cdf_eq_real] at b
  exact b.trans (measureReal_mono (Iic_subset_Iio.mpr h))

theorem below_quant {ν : ProbabilityMeasure ℝ} {u a : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (h : a < quant ν u) : (ν : Measure ℝ).real (Iio a) < u := by
  have b := lt_of_not_ge (mt (quant_le ν hu a).mpr h.not_ge)
  rw [cdf_eq_real] at b
  exact (measureReal_mono Iio_subset_Iic_self).trans_lt b

#print axioms quant_map
end PolygonTests.Grid
