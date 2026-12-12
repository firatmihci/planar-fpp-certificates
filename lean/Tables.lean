import Rounding

/-! Construction of a finite law catalogue with rational cumulative masses.
The grid is independent of the input law. -/
open Filter MeasureTheory Topology Set
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

theorem PairClose.moment {η ν : ProbabilityMeasure ℝ} {n : ℕ} {K : ℝ}
    (h : PairClose η ν n K) (m : Second (fourDraws ν) fourMin K) :
    Second (fourDraws η) fourMin K := by
  obtain ⟨ρ,first,last,order,_⟩ := h
  let law := fun _ : Fin 4 => (ρ : Measure (ℝ × ℝ))
  let π := Measure.infinitePi law
  let x := fun a : Fin 4 → ℝ × ℝ => fun i => (a i).1
  let y := fun a : Fin 4 → ℝ × ℝ => fun i => (a i).2
  have mx : Measurable x := Measurable.of_eval (fun i => (measurable_pi_apply i).fst)
  have my : Measurable y := Measurable.of_eval (fun i => (measurable_pi_apply i).snd)
  have xlaw : π.map x = fourDraws η :=
    (Measure.infinitePi_map_pi law (f := fun _ => Prod.fst) (fun _ => measurable_fst)).trans
      (congrArg Measure.infinitePi (funext fun _ => first))
  have ylaw : π.map y = fourDraws ν :=
    (Measure.infinitePi_map_pi law (f := fun _ => Prod.snd) (fun _ => measurable_snd)).trans
      (congrArg Measure.infinitePi (funext fun _ => last))
  have together : ∀ᵐ a ∂π, ∀ i, 0 ≤ x a i ∧ x a i ≤ y a i := by
    apply ae_all_iff.mpr
    intro i
    exact ae_of_ae_map (μ := π) (p := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ p.1 ≤ p.2)
      (measurable_pi_apply i).aemeasurable (by rwa [Measure.infinitePi_map_eval law i])
  have le : ∀ᵐ a ∂π, fourMin (x a)^2 ≤ fourMin (y a)^2 := by
    filter_upwards [together] with a ha
    apply pow_le_pow_left₀
    · exact le_min (le_min (le_min (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
    · exact min_le_min (min_le_min (min_le_min (ha 0).2 (ha 1).2) (ha 2).2) (ha 3).2
  have b := m.pull my measurable_fourMin ylaw
  have int := b.1.mono_nonneg ((measurable_fourMin.comp mx).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (fun _ => sq_nonneg _)) le
  have mb := (measurable_fourMin.pow_const 2).aestronglyMeasurable (μ := π.map x)
  rw [← xlaw]
  refine ⟨(integrable_map_measure mb mx.aemeasurable).mpr int,?_⟩
  rw [integral_map mx.aemeasurable mb]
  exact (integral_mono_ae int b.1 le).trans b.2

namespace Mesh
variable {K : ℝ} {n : ℕ} (g : Mesh K n)

theorem stays {ν : ProbabilityMeasure ℝ} (h : ν ∈ classSet K) :
    g.table (g.encode ν) ∈ classSet K := by
  refine ⟨?_,g.cutoff h,(g.paired h).moment h.2.2⟩
  change ∀ᵐ t ∂uniformDraw.map (g.rate (g.encode ν)), 0 ≤ t
  rw [ae_map_iff (p := fun t : ℝ => 0 ≤ t) (g.rate_meas _).aemeasurable measurableSet_Ici]
  exact Eventually.of_forall fun u => mul_nonneg (Nat.cast_nonneg _) g.step_pos.le

theorem sorted (ν : ProbabilityMeasure ℝ) : Monotone (g.encode ν) := by
  intro i j ij
  apply Fin.le_def.mpr
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine measureReal_mono ?_
  apply Iio_subset_Iio
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ ij)) g.step_pos.le

theorem cumulative {c : g.Code} (hc : Monotone c) (i : Fin g.J) :
    g.atLevel (g.table c) i = g.cut c i := by
  have mono : Monotone (g.cut c) := fun j k h =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc h)) (by positivity)
  have eq : g.rate c ⁻¹' Iio (((i.val+1 : ℕ) : ℝ) * (1/(K*n))) = Iic (g.cut c i) := by
    ext u
    simp only [mem_preimage,mem_Iio,rate,mul_lt_mul_iff_left₀ g.step_pos,
      Nat.cast_lt,mem_Iic]
    constructor
    · intro h
      exact le_of_not_gt (fun gt => h.not_ge (g.rank_lower gt))
    · intro h
      apply Nat.lt_succ_of_le
      apply Finset.sup_le
      intro j _
      split
      · rename_i lt
        exact show j < i from lt_of_not_ge (fun ge => lt.not_ge (h.trans (mono ge)))
      · exact Nat.zero_le _
  have p : (0:ℝ) < g.N := by exact_mod_cast g.np
  have nn : 0 ≤ g.cut c i := by unfold cut; positivity
  have hi : g.cut c i ≤ 1 :=
    (div_le_one p).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ (c i).isLt))
  change (uniformDraw.map (g.rate c)).real _ = _
  rw [measureReal_def,Measure.map_apply (g.rate_meas c) measurableSet_Iio,
    eq, draw_cdf nn hi, ENNReal.toReal_ofReal nn]

def laws : Finset ↥(classSet K) :=
  ((Set.finite_range (fun c : {c : g.Code // Monotone c} => g.table c.val)).preimage
    (Subtype.val_injective (p := fun ν => ν ∈ classSet K)).injOn).toFinset

def approximate (ν : ↥(classSet K)) : ↥(classSet K) :=
  ⟨g.table (g.encode ν.val),g.stays ν.property⟩

theorem listed (ν : ↥(classSet K)) : g.approximate ν ∈ g.laws := by
  rw [laws,Set.Finite.mem_toFinset]
  exact ⟨⟨g.encode ν.val,g.sorted ν.val⟩,rfl⟩

end Mesh

def grids (k n : ℕ) : Finset (Laws k) :=
  if h : 1 ≤ n then (mesh k n h).laws else ∅

def approximate (k n : ℕ) (ν : Laws k) : Laws k :=
  if h : 1 ≤ n then (mesh k n h).approximate ν else ν

theorem grids_cover (k n : ℕ) (hn : 1 ≤ n) (ν : Laws k) :
    approximate k n ν ∈ grids k n ∧
      PairClose (approximate k n ν).val ν.val n ((k:ℝ)+3) := by
  simp only [grids,approximate, dite_eq_left hn]
  exact ⟨(mesh k n hn).listed ν,(mesh k n hn).paired ν.property⟩

#print axioms grids_cover
#print axioms Mesh.cumulative
end PolygonTests.Grid
