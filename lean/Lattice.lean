import Local

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace PolygonTests.Grid

variable {Ω : Type}

/-- These are the only norm properties used. For g(x,y) = norm(y−x),
the two bounds follow from square symmetry with c = norm(1,0). -/
structure Gauge (g : V → V → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  tri : ∀ x y z, g x z ≤ g x y + g y z
  lower : ∀ x y, c * δ x y ≤ g x y
  upper : ∀ x y, g x y ≤ 2 * c * δ x y
  scale : ∀ (n : ℕ) (z : V), g 0 (n • z) = n * g 0 z

noncomputable def toWalk {X : Edge → Ω → ℝ} {g : V → V → ℝ} {c : ℝ}
    {r L N : ℕ} (hL : 0 < L) (hg : Gauge g c) {ω : Ω}
    (nn : ∀ e, 0 ≤ X e ω) {p : ℕ → V} (hp : route p N) :
    Walk (moves r) (fun z => ω ∈ fast X g r L z) r L (c*L) where
  N := N
  cell i := block L (p i)
  d i j := δ (p i) (p j)
  G i j := g (p i) (p j)
  time := elapsed X ω p
  diag i := by simp [δ]
  unitStep i j _ hj := by
    have step := hp j hj
    have near : δ (p j) (p (j+1)) ≤ 1 := by
      unfold adjacent at step
      unfold δ
      omega
    exact (triangle _ (p j) _).trans (Nat.add_le_add_left near _)
  forward _ _ ij _ := sum_le_sum_of_subset_of_nonneg (range_mono ij) (fun _ _ _ => nn _)
  triangle i j _ _ := hg.tri _ (p j) _
  jump a i _ _ eq := by
    have d := block_diam (x := p a) (y := p i) hL eq.symm
    apply (hg.upper _ _).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast d) (by have := hg.pos; positivity)
  reach i b _ _ le := by
    refine ⟨reachable hL le, (hg.upper _ _).trans ?_⟩
    calc
      _ ≤ 2 * c * (↑(r*L) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by have := hg.pos; positivity)
      _ = _ := by push_cast; ring
  lower i b _ _ eq := by
    apply le_trans _ (hg.lower _ _)
    rw [eq,Nat.cast_mul]
    exact le_of_eq (by ring)
  good _ _ ib bn eq inside ok := good_segment hL hp ib bn eq inside ok

def connected (x : V) : Prop := ∃ (p : ℕ → V) (N : ℕ), route p N ∧ p 0 = 0 ∧ p N = x

theorem extend {x y : V} (hx : connected x) (step : adjacent x y) : connected y := by
  obtain ⟨p,N,hp,h0,hN⟩ := hx
  let q := fun j => if j ≤ N then p j else y
  refine ⟨q,N+1,?_,by simp [q,h0],by simp [q]⟩
  intro j hj
  by_cases h : j = N
  · subst j
    simpa [q,hN] using step
  · have a : j < N := by omega
    simpa [q,a.le,a] using hp j a

theorem connected_all (x : V) : connected x := by
  obtain ⟨x,y⟩ := x
  have h : connected (x,0) := by
    induction x using Int.inductionOn' with
    | b => exact 0
    | zero => exact ⟨fun _ => 0,0,by simp [route],rfl,rfl⟩
    | succ j _ ih => apply extend ih; simp [adjacent]
    | pred j _ ih => apply extend ih; simp [adjacent]
  induction y using Int.inductionOn' with
  | b => exact 0
  | zero => exact h
  | succ j _ ih => apply extend ih; simp [adjacent]
  | pred j _ ih => apply extend ih; simp [adjacent]

def costs (X : Edge → Ω → ℝ) (ω : Ω) (x : V) : Set ℝ :=
  {t | ∃ (p : ℕ → V) (N : ℕ), route p N ∧ p 0 = 0 ∧ p N = x ∧ t = elapsed X ω p N}

noncomputable def passage (X : Edge → Ω → ℝ) (ω : Ω) (x : V) :=
  sInf (costs X ω x)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Edge → Ω → ℝ} {g : V → V → ℝ} {c : ℝ} {r L : ℕ}

/-- One random finite correction works simultaneously for every destination.
A shortest path need not exist, since the estimate passes to the infimum. -/
theorem passage_bound (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (nn : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ X e ω) (hg : Gauge g c)
    (hr : 4 ≤ r) (hL : 0 < L)
    (small : ∀ z, μ.real (fast X g r L z) ≤ (1 / (4 * (D r : ℝ)))^(r * D r)) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ x : V, ((r : ℝ)-4) * g 0 x ≤ r * passage X ω x + C := by
  have pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h := ae_crossing hr hL (show 0 ≤ c * (L : ℝ) by have := hg.pos; positivity)
    (palette_card r) (by unfold D; positivity)
    (fun a => (moves_card r a).le) (fast_product hi hm g r L) small (block L 0)
  filter_upwards [h,nn] with ω hc nonneg
  obtain ⟨C,hC⟩ := hc
  refine ⟨C,fun x => ?_⟩
  rw [← sub_le_iff_le_add, mul_comm (r : ℝ), ← div_le_iff₀ pos]
  apply le_csInf
  · obtain ⟨p,N,hp,h0,hx⟩ := connected_all x
    exact ⟨_,p,N,hp,h0,hx,rfl⟩
  · rintro t ⟨p,N,hp,h0,hx,rfl⟩
    have z := hC (toWalk hL hg nonneg hp) (congrArg (block L) h0)
    change ((r : ℝ)-4) * g (p 0) (p N) ≤ r * (elapsed X ω p N - elapsed X ω p 0) + C at z
    rw [h0,hx, show elapsed X ω p 0 = 0 by simp [elapsed],sub_zero] at z
    rw [div_le_iff₀ pos]
    linarith

/-- Lemma 2 along each lattice direction. The asymptotic limit on that ray
is an explicit input, as in the use of the classical shape theorem. -/
theorem ray_lower (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (nn : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ X e ω) (hg : Gauge g c)
    (hr : 4 ≤ r) (hL : 0 < L)
    (small : ∀ z, μ.real (fast X g r L z) ≤ (1 / (4 * (D r : ℝ)))^(r * D r))
    (z : V) {m : ℝ}
    (limit : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => passage X ω (n • z) / n) atTop (𝓝 m)) :
    (1 - 4 / (r : ℝ)) * g 0 z ≤ m := by
  obtain ⟨ω,⟨C,hC⟩,conv⟩ := ((passage_bound hi hm nn hg hr hL small).and limit).exists
  have vanish : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h : ((r : ℝ)-4) * g 0 z ≤ r * m + 0 := by
    apply ge_of_tendsto ((conv.const_mul (r : ℝ)).add vanish)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hz := hC (n • z)
    rw [hg.scale] at hz
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ hn']
    linarith
  have rp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [show (1 - 4 / (r : ℝ)) = (r-4)/r by field_simp, div_mul_eq_mul_div, div_le_iff₀ rp]
  linarith

#print axioms passage_bound
#print axioms ray_lower
end PolygonTests.Grid
