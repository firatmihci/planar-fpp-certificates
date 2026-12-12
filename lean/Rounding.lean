import Mesh

/-! The grid is pinned at 1/K. Each moved threshold contributes at most
1/N to the discrepancy probability, and the cap costs another 1/n². -/
open Filter MeasureTheory Topology Set
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

theorem draw_le {s t : Set ℝ} (sub : ∀ u ∈ Ioo (0:ℝ) 1, u ∈ s → u ∈ t) :
    uniformDraw.real s ≤ uniformDraw.real t := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [draw_mem] with u hu
  exact sub u hu

namespace Mesh
variable {K : ℝ} {n : ℕ} (g : Mesh K n) {ν : ProbabilityMeasure ℝ}

theorem cutoff (h : ν ∈ classSet K) :
    (g.table (g.encode ν) : Measure ℝ).real (Iio (1/K)) ≤ 1/2-1/K := by
  have hp : 0 < K := by linarith [g.hK]
  have np : (0:ℝ) < n := by exact_mod_cast g.hn
  let i : Fin g.J := ⟨n-1,by have := g.jn; have := g.hn; omega⟩
  have eq : i.val + 1 = n := Nat.sub_add_cancel g.hn
  have level : ((i.val+1 : ℕ) : ℝ) * (1/(K*n)) = 1/K := by
    rw [eq]
    field_simp
  have b : g.atLevel ν i ≤ 1/2 - 1/K := by
    unfold atLevel
    rw [level]
    exact h.2.1
  have close : g.cut (g.encode ν) i ≤ 1/2 - 1/K := by
    obtain ⟨a,ha⟩ := g.mass
    apply (div_le_iff₀ (show 0 < (g.N:ℝ) by exact_mod_cast g.np)).mpr
    rw [← ha]
    apply Nat.cast_le.mpr
    apply Nat.ceil_le.mpr
    rw [ha]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  change (uniformDraw.map (g.rate (g.encode ν))).real _ ≤ _
  rw [measureReal_def,Measure.map_apply (g.rate_meas _) measurableSet_Iio]
  have nn : 0 ≤ 1/2 - 1/K := (show 0 ≤ g.atLevel ν i from measureReal_nonneg).trans b
  have v := draw_strip nn
  rw [sub_zero] at v
  refine le_trans (draw_le ?_) v
  intro u hu sm
  refine ⟨hu.1,le_of_not_gt fun gt => ?_⟩
  have r := g.rank_lower (close.trans_lt gt)
  exact (show g.rate (g.encode ν) u < 1/K from sm).not_ge
    (level.symm.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r) g.step_pos.le))

include g in
theorem high_tail (h : ν ∈ classSet K) :
    uniformDraw.real {u | K*(n:ℝ)^4 < quant ν u} ≤ 1/(n:ℝ)^2 := by
  have hk : 1 ≤ K := by linarith [g.hK]
  have kp : 0 < K := by linarith
  have np : (0:ℝ) < n := by exact_mod_cast g.hn
  let H := K * (n:ℝ)^4
  have hp : 0 < H := by unfold H; positivity
  have tail := four_tail h.2.2 hp.le
  have m : (ν : Measure ℝ).real (Ioi H) ≤ 1/(n:ℝ)^2 := by
    apply (pow_le_pow_iff_left₀ measureReal_nonneg (by positivity) (by decide : 4 ≠ 0)).mp
    apply le_of_mul_le_mul_right _ (show 0 < H^2 by positivity)
    refine tail.trans ?_
    unfold H
    field_simp
    nlinarith
  have e := quant_map ν
  change uniformDraw.real (quant ν ⁻¹' Ioi H) ≤ _
  rwa [measureReal_def,← Measure.map_apply (measurable_quant ν) measurableSet_Ioi,e]

def strips (ν : ProbabilityMeasure ℝ) (i : Fin g.J) :=
  Ioc (g.atLevel ν i) (g.cut (g.encode ν) i)

theorem strips_bound (ν : ProbabilityMeasure ℝ) :
    uniformDraw.real (⋃ i ∈ Finset.univ, g.strips ν i) ≤ 1/(n:ℝ)^2 := by
  apply (measureReal_biUnion_finset_le _ _).trans
  have est (i : Fin g.J) : uniformDraw.real (g.strips ν i) ≤ 1/g.N := by
    obtain ⟨b,t⟩ := g.cut_ceiling ν i
    exact (draw_strip b).trans (by linarith)
  refine le_trans (Finset.sum_le_sum (fun i _ => est i)) ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using g.error

theorem discrepancy (h : ν ∈ classSet K) :
    uniformDraw.real {u | g.rate (g.encode ν) u + 1/(K*n) < quant ν u} ≤ 2/(n:ℝ)^2 := by
  let A := {u | K*(n:ℝ)^4 < quant ν u}
  let B := ⋃ i ∈ Finset.univ, g.strips ν i
  refine le_trans (draw_le (t := A ∪ B) ?_)
    ((measureReal_union_le A B).trans ((add_le_add (g.high_tail h) (g.strips_bound ν)).trans
      (by rw [← add_div]; norm_num)))
  intro u hu bad
  by_cases high : K*(n:ℝ)^4 < quant ν u
  · exact Or.inl high
  right
  have bad' : (↑(g.rank (g.encode ν) u + 1) : ℝ) * (1/(K*n)) < quant ν u := by
    change g.rate (g.encode ν) u + 1/(K*n) < quant ν u at bad
    simpa only [rate,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using bad
  have low : g.rank (g.encode ν) u < g.J := by
    by_contra! ge
    apply high
    rw [← g.cap]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ_of_le ge)) g.step_pos.le) bad'
  let i : Fin g.J := ⟨_,low⟩
  refine mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,below_quant hu bad',?_⟩
  exact le_of_not_gt fun gt => (Nat.not_succ_le_self _) (g.rank_lower gt)

theorem paired (h : ν ∈ classSet K) :
    PairClose (g.table (g.encode ν)) ν n K := by
  let p (u : ℝ) := (g.rate (g.encode ν) u,quant ν u)
  have m : Measurable p := (g.rate_meas _).prodMk (measurable_quant ν)
  refine ⟨⟨uniformDraw.map p,⟨by rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,
    measure_univ]⟩⟩,?_,?_,?_,?_⟩
  · exact Measure.map_map measurable_fst m
  · exact (Measure.map_map measurable_snd m).trans (quant_map ν)
  · change ∀ᵐ v ∂uniformDraw.map p, 0 ≤ v.1 ∧ v.1 ≤ v.2
    rw [ae_map_iff (p := fun v : ℝ × ℝ => 0 ≤ v.1 ∧ v.1 ≤ v.2) m.aemeasurable
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd))]
    have pos : ∀ᵐ u ∂uniformDraw, 0 ≤ quant ν u :=
      ae_of_ae_map (p := fun t => 0 ≤ t) (measurable_quant ν).aemeasurable
        (by rw [quant_map]; exact h.1)
    filter_upwards [draw_mem,pos] with u hu nn
    exact ⟨mul_nonneg (Nat.cast_nonneg _) g.step_pos.le,g.rate_le hu nn⟩
  · change (uniformDraw.map p).real {v | v.1 + 1/(K*n) < v.2} ≤ _
    rw [measureReal_def,Measure.map_apply m
      (measurableSet_lt (measurable_fst.add_const (1/(K*n))) measurable_snd)]
    exact g.discrepancy h

#print axioms cutoff
#print axioms paired
end Mesh
end PolygonTests.Grid
