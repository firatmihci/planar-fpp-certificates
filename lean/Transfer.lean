import Box

/-! Quantitative transfer of an upper witness from a rounded table to the
original law. Only the one-edge discrepancy probability is needed. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology
noncomputable section
namespace PolygonTests.Grid

theorem absorb (y B n : ℝ) (hp : 0 < B) (hn : 0 < n) :
    y ≤ y^2 / (2*B*n) + B*n/2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (y - B*n)]

theorem loss_budget {n B M q p : ℝ} (hp : 0 < B) (hn : 0 < n) (hm : 1 ≤ M)
    (sq : q ≤ B^2) (prob : p ≤ M*(2/n^2)) :
    q / (2*B*n) + p * (B*n/2) ≤ 2*B*M/n := by
  calc
    _ ≤ B^2 / (2*B*n) + (M*(2/n^2)) * (B*n/2) :=
      add_le_add (div_le_div_of_nonneg_right sq (by positivity))
        (mul_le_mul_of_nonneg_right prob (by positivity))
    _ = (B/2+B*M)/n := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) hn.le

theorem loss {Ω : Type} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {x y : Ω → ℝ} {A : Set Ω} {B M n d : ℝ}
    (hp : 0 < B) (hn : 0 < n) (hm : 1 ≤ M) (hd : 0 ≤ d)
    (mx : Integrable x π) (my : Measurable y) (nn : ∀ᵐ ω ∂π, 0 ≤ x ω)
    (sq : Second π y (B^2)) (ma : MeasurableSet A)
    (prob : π.real A ≤ M*(2/n^2)) (good : ∀ ω, ω ∉ A → y ω ≤ x ω + M*d) :
    (∫ ω, y ω ∂π) ≤ (∫ ω, x ω ∂π) + (M*d + 2*B*M/n) := by
  have yi := sq.first my
  have h1 : Integrable (fun a => x a + M*d) π := mx.add (integrable_const (M*d))
  have h2 := sq.1.div_const (2*B*n)
  have h12 : Integrable (fun a => x a + M*d + (y a)^2 / (2*B*n)) π := h1.add h2
  have h3 := (integrable_const (μ := π) (B*n/2)).indicator ma
  have major : (∫ ω, y ω ∂π) ≤ ∫ ω, x ω + M*d + (y ω)^2 / (2*B*n) +
        A.indicator (fun _ => B*n/2) ω ∂π := by
    apply integral_mono_ae yi ((h1.add h2).add h3)
    filter_upwards [nn] with ω nonneg
    change y ω ≤ x ω + M*d + (y ω)^2 / (2*B*n) + A.indicator (fun _ => B*n/2) ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      have hmd : 0 ≤ M*d := by positivity
      linarith [absorb (y ω) B n hp hn]
    · rw [Set.indicator_of_notMem h,add_zero]
      exact (good ω h).trans (le_add_of_nonneg_right (by positivity))
  rw [integral_add h12 h3, integral_add h1 h2,
    integral_add mx (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_div, integral_indicator_const _ ma, smul_eq_mul] at major
  linarith [loss_budget hp hn hm sq.2 prob]

/-- First sample: rounded. Second sample: original. -/
def Close (η ν : Measure Env) (n : ℕ) (K : ℝ) :=
  ∃ π : Measure (Env × Env), IsProbabilityMeasure π ∧
    π.map Prod.fst = η ∧ π.map Prod.snd = ν ∧
    (∀ᵐ a ∂π, ∀ e, 0 ≤ a.1 e ∧ a.1 e ≤ a.2 e) ∧
    ∀ e, π.real {a | a.1 e + 1/(K*n) < a.2 e} ≤ 2/(n : ℝ)^2

theorem Close.cheaper {η ν : Measure Env} {n : ℕ} {K : ℝ} (h : Close η ν n K) :
    Cheaper η ν := by
  obtain ⟨π,_,m1,m2,le,_⟩ := h
  exact ⟨π,m1,m2,le.mono (fun _ hx e => (hx e).2)⟩

def Box.fee (b : Box) (K : ℝ) (n : ℕ) :=
  b.edges.card * (1/(K*n)) + 2 * b.bound K * b.edges.card / n

theorem Box.fee_vanishes (b : Box) (K : ℝ) :
    Tendsto (b.fee K) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => ((b.edges.card : ℝ) / K) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have d : Tendsto (fun n : ℕ => 2 * b.bound K * b.edges.card / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold fee
  simpa only [zero_add,div_eq_mul_inv,mul_inv_rev,one_mul,mul_one,mul_assoc,
    mul_comm,mul_left_comm] using a.add d

theorem Box.fee_nn (b : Box) {K : ℝ} (hK : 1 ≤ K) (n : ℕ) : 0 ≤ b.fee K n := by
  have := b.bound_pos hK
  unfold fee
  positivity

theorem Box.transfer (b : Box) {η ν : Measure Env} {n : ℕ} {K : ℝ}
    (hK : 1 ≤ K) (hn : 1 ≤ n) (close : Close η ν n K)
    (cheap : Integrable b.time η) (sq : Second ν b.time (b.bound K ^ 2)) :
    (∫ x, b.time x ∂ν) ≤ (∫ x, b.time x ∂η) + b.fee K n := by
  obtain ⟨π,prob,rfl,rfl,nn,rare⟩ := close
  let d := 1/(K*n)
  let bad := fun e : Edge => {a : Env × Env | a.1 e + d < a.2 e}
  let A := ⋃ e ∈ b.edges, bad e
  have ma : MeasurableSet A := by
    apply MeasurableSet.biUnion b.edges.countable_toSet
    intro e _
    have fst : Measurable fun a : Env × Env => a.1 e := (measurable_weights e).comp measurable_fst
    have snd : Measurable fun a : Env × Env => a.2 e := (measurable_weights e).comp measurable_snd
    exact measurableSet_lt (fst.add_const d) snd
  have union : π.real A ≤ b.edges.card * (2/(n : ℝ)^2) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul b.edges (fun e => π.real (bad e)) (2/(n : ℝ)^2) (fun e _ => rare e)
  have tm := b.time_cont.measurable
  rw [integral_map measurable_snd.aemeasurable tm.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable tm.aestronglyMeasurable]
  have hM : (1 : ℝ) ≤ b.edges.card := by exact_mod_cast b.ec
  refine loss (A := A) (d := d) (b.bound_pos hK) (by exact_mod_cast hn : (0 : ℝ) < n) hM
    (by unfold d; positivity) (cheap.comp_measurable measurable_fst) (tm.comp measurable_snd)
    (nn.mono (fun _ h => b.time_nn (fun e => (h e).1)))
    (sq.pull measurable_snd tm rfl) ma union ?_
  intro a ha
  exact b.perturb (by unfold d; positivity) (fun e he =>
    le_of_not_gt fun badE => ha (Set.mem_iUnion₂.mpr ⟨e,he,badE⟩))

#print axioms Box.transfer
end PolygonTests.Grid
