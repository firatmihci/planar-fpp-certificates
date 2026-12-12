import Net

/-!
Exact lower comparison for a fixed law, expressed by one sequence of finite
box probability tests. No compactness or continuity in the law is needed.
-/
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace PolygonTests.Grid

theorem delta_scale (n : ℕ) (z : V) : δ 0 (n • z) = n * δ 0 z := by
  have aux (a : ℤ) : (0 - n • a).natAbs = n * (0 - a).natAbs := by
    rw [nsmul_eq_mul,zero_sub,zero_sub,Int.natAbs_neg,Int.natAbs_neg,Int.natAbs_mul]
    rfl
  unfold δ
  rw [Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,aux,aux,
    mul_max_of_nonneg _ _ (Nat.zero_le n)]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Edge → Ω → ℝ} {M g : V → V → ℝ} {c d : ℝ}

omit [IsProbabilityMeasure μ] in
theorem shape_ray (shape : ShapeAtZero μ X M) (hm : Gauge M c) (z : V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => passage X ω (n • z) / n) atTop (𝓝 (M 0 z)) := by
  have all := ae_all_iff.mpr (fun i : ℕ => shape (1 / ((i : ℝ) + 1)) (by positivity))
  filter_upwards [all] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have a : 0 < (δ 0 z : ℝ) + 1 := by positivity
  obtain ⟨i,small⟩ := exists_nat_one_div_lt (div_pos (half_pos ep) a)
  let t := 1 / ((i : ℝ)+1)
  have tight : t * δ 0 z < ε / 2 := by
    have u : t * ((δ 0 z : ℝ) + 1) < ε / 2 := (lt_div_iff₀ a).mp small
    have tp : 0 < t := by unfold t; positivity
    linarith
  obtain ⟨k,hk⟩ := hω i
  have zero : Tendsto (fun n : ℕ => (k : ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [zero.eventually_lt_const (half_pos ep),eventually_ge_atTop 1] with n hn np
  have npos : (0 : ℝ) < n := by exact_mod_cast np
  have bound := hk (n • z)
  rw [hm.scale,delta_scale,Nat.cast_mul] at bound
  change |passage X ω (n • z) - n * M 0 z| ≤ t * (n * (δ 0 z : ℝ)) + k at bound
  rw [Real.dist_eq,div_sub' npos.ne',abs_div,abs_of_pos npos,div_lt_iff₀ npos]
  linarith [mul_lt_mul_of_pos_right tight npos,(div_lt_iff₀ npos).mp hn]

noncomputable def scaleDown (r : ℕ) (g : V → V → ℝ) : V → V → ℝ :=
  fun x y => (1 - 1 / (r : ℝ)) * g x y

theorem smaller_gauge {r : ℕ} (hr : 10 ≤ r) (h : Gauge g d) :
    Gauge (scaleDown r g) ((1 - 1 / (r : ℝ)) * d) := by
  have hp : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have rp : (0 : ℝ) < r := by linarith
  have pos : (0 : ℝ) < 1 - 1 / (r : ℝ) := sub_pos.mpr ((div_lt_one rp).mpr hp)
  constructor
  · exact mul_pos pos h.pos
  · intro x y z
    unfold scaleDown
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.tri _ _ _) pos.le
  · intro x y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lower x y) pos.le
  · intro x y
    unfold scaleDown
    apply le_trans (mul_le_mul_of_nonneg_left (h.upper x y) pos.le)
    exact le_of_eq (by ring)
  · intro n z
    unfold scaleDown
    rw [h.scale]
    ring

def BoxTests (μ : Measure Ω) (X : Edge → Ω → ℝ) (g : V → V → ℝ) : Prop :=
  ∀ r : ℕ, 10 ≤ r → ∃ L : ℕ, 0 < L ∧
    μ.real (fast X (scaleDown r g) r L 0) < (1 / (4 * (D r : ℝ)))^(r * D r)

/-- For translation-invariant gauge distances, a comparison on all lattice
vectors is equivalent to arbitrarily accurate single-box tests. -/
theorem box_iff (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (iid : ∀ e f, μ.map (X e) = μ.map (X f)) (nn : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ X e ω)
    (shape : ShapeAtZero μ X M) (Mnorm : Gauge M c)
    (Minv : ∀ x y v, M (x-v) (y-v) = M x y)
    (gnorm : Gauge g d) (ginv : ∀ x y v, g (x-v) (y-v) = g x y) :
    (∀ z, g 0 z ≤ M 0 z) ↔ BoxTests μ X g := by
  constructor
  · intro comp r hr
    have rp : 0 < r := by omega
    have dp := gnorm.pos
    have ep : 0 < d / (4 * (r : ℝ)) := by positivity
    have gap : ∀ x y, scaleDown r g x y + 4 * (d / (4 * (r : ℝ))) * δ x y ≤ M x y := by
      intro x y
      have le := comp (y-x)
      have a := Minv x y x
      have b := ginv x y x
      rw [sub_self] at a b
      rw [a,b] at le
      apply le_trans _ le
      unfold scaleDown
      have lower := gnorm.lower x y
      field_simp
      linarith
    have small := fast_vanish hi hm iid nn shape Mnorm Minv ep gap rp
    have target : (0 : ℝ) < (1 / (4 * (D r : ℝ)))^(r * D r) := by unfold D; positivity
    exact ((eventually_ge_atTop 1).and (small.eventually_lt_const target)).exists
  · intro tests z
    have lim (a : ℝ) : Tendsto (fun r : ℕ => 1 - a / (r : ℝ)) atTop (𝓝 1) := by
      have vanish : Tendsto (fun r : ℕ => a / (r : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub vanish
    have bound : 1 * (1 * g 0 z) ≤ M 0 z := by
      apply le_of_tendsto ((lim 4).mul ((lim 1).mul_const (g 0 z)))
      filter_upwards [eventually_ge_atTop 10] with r hr
      obtain ⟨L,hL,small⟩ := tests r hr
      have inv : ∀ x y v, scaleDown r g (x-v) (y-v) = scaleDown r g x y := by
        intro x y v
        unfold scaleDown
        rw [ginv]
      exact one_box_lower hi hm iid nn (smaller_gauge hr gnorm) inv (by omega) hL
        small.le z (shape_ray shape Mnorm z)
    simpa using bound

#print axioms box_iff
end PolygonTests.Grid
