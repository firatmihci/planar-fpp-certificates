import Classes

/-! Continuity of the i.i.d. product law, for any countable set of coordinates. -/
open Filter MeasureTheory Topology
open scoped Classical NNReal ENNReal
noncomputable section
namespace PolygonTests.Grid

def copies (ι : Type) (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure (ι → ℝ) :=
  ⟨Measure.infinitePi (fun _ : ι => (ν : Measure ℝ)), inferInstance⟩

def Regular (ν : ProbabilityMeasure ℝ) (s : Set ℝ) : Prop :=
  MeasurableSet s ∧ (ν : Measure ℝ) (frontier s) = 0

theorem Regular.inter {ν : ProbabilityMeasure ℝ} {s t : Set ℝ}
    (hs : Regular ν s) (ht : Regular ν t) : Regular ν (s ∩ t) :=
  ⟨hs.1.inter ht.1,measure_mono_null (frontier_inter_subset s t) (measure_union_null
    (measure_mono_null Set.inter_subset_left hs.2) (measure_mono_null Set.inter_subset_right ht.2))⟩

theorem regular_small (ν : ProbabilityMeasure ℝ) (x : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 x) :
    ∃ t, Regular ν t ∧ t ∈ 𝓝 x ∧ t ⊆ s := by
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r,⟨rp,ra⟩,zero⟩ := exists_null_frontier_thickening (ν : Measure ℝ) {x} ha
  rw [Metric.thickening_singleton] at zero
  exact ⟨_,⟨Metric.isOpen_ball.measurableSet,zero⟩,Metric.ball_mem_nhds x rp,
    (Metric.ball_subset_ball ra.le).trans sub⟩

variable {ι : Type}

def cylinders (ι : Type) (ν : ProbabilityMeasure ℝ) : Set (Set (ι → ℝ)) :=
  {s | ∃ (I : Finset ι) (t : ι → Set ℝ), (∀ i, Regular ν (t i)) ∧ s = (I : Set ι).pi t}

theorem cylinders_pi (ν : ProbabilityMeasure ℝ) : IsPiSystem (cylinders ι ν) := by
  rintro _ ⟨I,s,hs,rfl⟩ _ ⟨J,t,ht,rfl⟩ _
  have full : Regular ν Set.univ := ⟨MeasurableSet.univ, by simp⟩
  let u (i : ι) := (if i ∈ I then s i else Set.univ) ∩ (if i ∈ J then t i else Set.univ)
  refine ⟨I ∪ J,u,fun i => Regular.inter ?_ ?_,?_⟩
  · split
    · exact hs _
    · exact full
  · split
    · exact ht _
    · exact full
  · ext x
    simp only [Set.mem_inter_iff,Set.mem_pi,Finset.mem_coe,Finset.mem_union,u]
    constructor
    · rintro ⟨h,g⟩ i _
      constructor
      · split
        · exact h _ (by assumption)
        · exact Set.mem_univ _
      · split
        · exact g _ (by assumption)
        · exact Set.mem_univ _
    · intro h
      constructor
      · intro i hi
        simpa [hi] using (h i (Or.inl hi)).1
      · intro i hi
        simpa [hi] using (h i (Or.inr hi)).2

theorem cylinder_mass (ν : ProbabilityMeasure ℝ) (I : Finset ι) {t : ι → Set ℝ}
    (hm : ∀ i, MeasurableSet (t i)) : copies ι ν ((I : Set ι).pi t) = ∏ i ∈ I, ν (t i) := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.ofNNReal_finsetProd]
  simp_rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact Measure.infinitePi_pi _ fun i _ => hm i

theorem continuous_copies (ι : Type) [Countable ι] : Continuous (copies ι) := by
  apply continuous_iff_continuousAt.mpr
  intro ν
  apply (cylinders_pi ν).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨I,t,ht,rfl⟩
    exact MeasurableSet.pi I.countable_toSet fun i _ => (ht i).1
  · intro u ho x hx
    have hu := ho.mem_nhds hx
    rw [nhds_pi, Filter.mem_pi'] at hu
    obtain ⟨I,t,ht,sub⟩ := hu
    choose s reg hn inc using fun i => regular_small ν _ _ (ht i)
    exact ⟨_,⟨I,s,reg,rfl⟩,set_pi_mem_nhds I.finite_toSet (fun i _ => hn i),
      (Set.pi_mono (fun i _ => inc i)).trans sub⟩
  · rintro _ ⟨I,t,ht,rfl⟩
    simp_rw [cylinder_mass _ I (fun i => (ht i).1)]
    apply tendsto_finsetProd
    intro i _
    apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto tendsto_id
    rw [ProbabilityMeasure.coeFn_def]
    simp [(ht i).2]

theorem continuous_city : Continuous city := continuous_copies Edge

theorem metropolis_weak (k : ℕ) : Continuous (metropolis k) :=
  continuous_city.comp continuous_subtype_val

#print axioms continuous_copies
end PolygonTests.Grid
