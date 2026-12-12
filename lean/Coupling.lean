import Refined

/-! Independent replication of a one-edge coupling on all coordinates,
with the actual one-coordinate probability retained. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace PolygonTests.Grid

def city (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure Env :=
  ⟨Measure.infinitePi (fun _ : Edge => (ν : Measure ℝ)), inferInstance⟩

theorem city_indep (ν : ProbabilityMeasure ℝ) : iIndepFun weights (city ν) :=
  iIndepFun_infinitePi (P := fun _ : Edge => (ν : Measure ℝ))
    (X := fun _ => id) (fun _ => measurable_id)

theorem city_marginal (ν : ProbabilityMeasure ℝ) (e : Edge) :
    (city ν : Measure Env).map (weights e) = ν :=
  Measure.infinitePi_map_eval (fun _ : Edge => (ν : Measure ℝ)) e

theorem city_nn {ν : ProbabilityMeasure ℝ} (nn : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t) :
    ∀ᵐ x ∂(city ν : Measure Env), ∀ e, 0 ≤ x e := by
  apply ae_all_iff.mpr
  intro e
  exact ae_of_ae_map (μ := (city ν : Measure Env)) (p := fun t => 0 ≤ t)
    (measurable_weights e).aemeasurable (by rwa [city_marginal])

def PairClose (η ν : ProbabilityMeasure ℝ) (n : ℕ) (K : ℝ) : Prop :=
  ∃ ρ : ProbabilityMeasure (ℝ × ℝ),
    (ρ : Measure (ℝ × ℝ)).map Prod.fst = η ∧
    (ρ : Measure (ℝ × ℝ)).map Prod.snd = ν ∧
    (∀ᵐ p ∂(ρ : Measure (ℝ × ℝ)), 0 ≤ p.1 ∧ p.1 ≤ p.2) ∧
    (ρ : Measure (ℝ × ℝ)).real {p | p.1 + 1/(K*n) < p.2} ≤ 2/(n : ℝ)^2

def splitPairs (x : Edge → ℝ × ℝ) : Env × Env := (fun e => (x e).1, fun e => (x e).2)

theorem measurable_split : Measurable splitPairs :=
  (Measurable.of_eval (fun e => (measurable_pi_apply e).fst)).prodMk
    (Measurable.of_eval (fun e => (measurable_pi_apply e).snd))

theorem PairClose.lift {η ν : ProbabilityMeasure ℝ} {n : ℕ} {K : ℝ}
    (h : PairClose η ν n K) : Close (city η) (city ν) n K := by
  obtain ⟨ρ,hη,hν,order,rare⟩ := h
  let law := fun _ : Edge => (ρ : Measure (ℝ × ℝ))
  let π := Measure.infinitePi law
  have coord (e : Edge) : π.map (fun x => x e) = ρ := Measure.infinitePi_map_eval law e
  refine ⟨π.map splitPairs,⟨by rw [Measure.map_apply measurable_split MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩,?_,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst measurable_split]
    exact (Measure.infinitePi_map_pi law (f := fun _ => Prod.fst)
      (fun _ => measurable_fst)).trans (congrArg Measure.infinitePi (funext fun _ => hη))
  · rw [Measure.map_map measurable_snd measurable_split]
    exact (Measure.infinitePi_map_pi law (f := fun _ => Prod.snd)
      (fun _ => measurable_snd)).trans (congrArg Measure.infinitePi (funext fun _ => hν))
  · apply ae_all_iff.mpr
    intro e
    have a : Measurable fun x : Env × Env => x.1 e := (measurable_weights e).comp measurable_fst
    have b : Measurable fun x : Env × Env => x.2 e := (measurable_weights e).comp measurable_snd
    rw [ae_map_iff (μ := π) (p := fun x : Env × Env => 0 ≤ x.1 e ∧ x.1 e ≤ x.2 e) measurable_split.aemeasurable
      ((measurableSet_le (measurable_const (a := (0 : ℝ))) a).inter (measurableSet_le a b))]
    exact ae_of_ae_map (μ := π) (p := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ p.1 ≤ p.2)
      (measurable_pi_apply e).aemeasurable (by rwa [coord])
  · intro e
    have a : Measurable fun x : Env × Env => x.1 e := (measurable_weights e).comp measurable_fst
    have b : Measurable fun x : Env × Env => x.2 e := (measurable_weights e).comp measurable_snd
    rw [measureReal_def, Measure.map_apply measurable_split
      (measurableSet_lt (a.add_const (1/(K*n))) b)]
    rw [measureReal_def, ← coord e, Measure.map_apply (measurable_pi_apply e)
      (measurableSet_lt (measurable_fst.add_const (1/(K*n))) measurable_snd)] at rare
    exact rare

#print axioms PairClose.lift
end PolygonTests.Grid
