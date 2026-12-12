import Rare
import Mathlib.Probability.Independence.Basic

open Filter MeasureTheory ProbabilityTheory Finset
namespace PolygonTests
variable {Ω ι α κ : Type}

/-- An event measurable using only the variables in the specified set. -/
def Uses (X : ι → Ω → ℝ) (s : Set ι) (A : Set Ω) : Prop :=
  ∃ b : Set (s → ℝ), MeasurableSet b ∧ A = (fun ω (i : s) => X i ω) ⁻¹' b

theorem Uses.mono {X : ι → Ω → ℝ} {s t : Set ι} {A : Set Ω}
    (h : Uses X s A) (st : s ⊆ t) : Uses X t A := by
  obtain ⟨b,hb,rfl⟩ := h
  let f : (t → ℝ) → (s → ℝ) := fun g i => g ⟨i,st i.property⟩
  exact ⟨f ⁻¹' b, hb.preimage (Measurable.of_eval (fun i => measurable_pi_apply _)), rfl⟩

theorem uses_inter {X : ι → Ω → ℝ} {s : Set ι} {A B : Set Ω}
    (h : Uses X s A) (h' : Uses X s B) : Uses X s (A ∩ B) := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := h'
  exact ⟨b ∩ c,hb.inter hc,rfl⟩

theorem uses_all {X : ι → Ω → ℝ} {s : Set ι} {bad : α → Set Ω}
    {w : Finset α} (h : ∀ z ∈ w, Uses X s (bad z)) : Uses X s (allBad bad w) := by
  classical
  induction w using Finset.induction_on with
  | empty =>
    refine ⟨Set.univ,MeasurableSet.univ,?_⟩
    simp [allBad]
  | @insert a w _ ih =>
    have h1 := h a (mem_insert_self _ _)
    have h2 := ih (fun z hz => h z (mem_insert_of_mem hz))
    simpa [allBad] using uses_inter h1 h2

theorem product_of_disjoint [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    {color : α → κ} {region : α → Set ι} {bad : α → Set Ω}
    (loc : ∀ z, Uses X (region z) (bad z))
    (sep : ∀ u v, color u = color v → u ≠ v → Disjoint (region u) (region v)) :
    ColorProduct μ bad color := by
  classical
  intro w
  induction w using Finset.induction_on with
  | empty => simp [allBad]
  | @insert a w fresh ih =>
    rintro ⟨c,col⟩
    have common : ∀ z ∈ w, color z = c := fun z hz => col z (mem_insert_of_mem hz)
    let t := ⋃ z ∈ w, region z
    have dis : Disjoint (region a) t := by
      refine Set.disjoint_left.mpr ?_
      intro i hai hit
      obtain ⟨z,hz,hiz⟩ := Set.mem_iUnion₂.mp hit
      have same := (col a (mem_insert_self _ _)).trans (common z hz).symm
      exact Set.disjoint_left.mp (sep a z same (by rintro rfl; contradiction)) hai hiz
    have h : Uses X t (allBad bad w) :=
      uses_all (fun z hz => (loc z).mono (fun _ he => Set.mem_iUnion₂.mpr ⟨z,hz,he⟩))
    have mul : μ (bad a ∩ allBad bad w) = μ (bad a) * μ (allBad bad w) := by
      obtain ⟨b,hb,eb⟩ := loc a
      obtain ⟨d,hd,ed⟩ := h
      rw [eb,ed]
      exact (hi.indepFun_set _ _ dis hm).measure_inter_preimage_eq_mul b d hb hd
    rw [prod_insert fresh, ← ih ⟨c,common⟩,
      show allBad bad (insert a w) = bad a ∩ allBad bad w by simp [allBad],
      measureReal_def, mul, ENNReal.toReal_mul]
    rfl

#print axioms product_of_disjoint
end PolygonTests
