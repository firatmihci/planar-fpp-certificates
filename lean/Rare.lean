import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.Pigeonhole

open Filter MeasureTheory Finset
open scoped ENNReal
namespace PolygonTests

/-! Simultaneous bounds for a family of walks starting at a given cell.
An element of footprints is the set of departure cells, without multiplicity.
The witnesses below consist of distinct cells of a single colour. -/

variable {α κ Ω : Type} [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Ω]

def footprints (moves : α → Finset α) : ℕ → α → Finset (Finset α)
  | 0, _ => {∅}
  | k+1, a => (moves a).biUnion fun b =>
      (footprints moves k b).image (fun u => insert a u)

theorem footprint_count (moves : α → Finset α) {D : ℕ}
    (fan : ∀ a, (moves a).card ≤ D) (k : ℕ) (a : α) :
    (footprints moves k a).card ≤ D^k := by
  induction k generalizing a with
  | zero => simp [footprints]
  | succ k ih =>
    rw [footprints, pow_succ']
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ (D^k) (fun b _ => card_image_le.trans (ih b))).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (fan a)

theorem footprint_size (moves : α → Finset α) (k : ℕ) (a : α)
    (u : Finset α) (hu : u ∈ footprints moves k a) : u.card ≤ k := by
  induction k generalizing a u with
  | zero => simp [footprints] at hu; simp [hu]
  | succ k ih =>
    rw [footprints] at hu
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih b v hv))

open scoped Classical in
noncomputable def certificates (moves : α → Finset α) (color : α → κ)
    (r D k : ℕ) (a : α) : Finset (Finset α) :=
  ((footprints moves k a).biUnion Finset.powerset).filter fun w =>
    k ≤ r * D * w.card ∧ ∃ c, ∀ z ∈ w, color z = c

theorem certificate_count {moves : α → Finset α} (color : α → κ) {D : ℕ}
    (fan : ∀ a, (moves a).card ≤ D) (r k : ℕ) (a : α) :
    (certificates moves color r D k a).card ≤ (2 * D)^k := by
  unfold certificates
  apply (card_filter_le _ _).trans
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ (2^k) ?_).trans ?_
  · intro u hu
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (footprint_size _ _ _ _ hu)
  · rw [smul_eq_mul, mul_pow, mul_comm (2^k)]
    exact Nat.mul_le_mul_right _ (footprint_count _ fan _ _)

theorem find_certificate {moves : α → Finset α} {color : α → κ}
    {r D k : ℕ} {a : α} {u b : Finset α}
    (colors : Fintype.card κ = D) (dpos : 0 < D)
    (hu : u ∈ footprints moves k a) (hb : b ⊆ u) (many : k ≤ r * b.card) :
    ∃ w ∈ certificates moves color r D k a, w ⊆ b := by
  classical
  let f := fun c => (b.filter fun z => color z = c).card
  have pos : (univ : Finset κ).Nonempty := card_pos.mp (by rw [card_univ,colors]; exact dpos)
  obtain ⟨c,_,hc⟩ := univ.exists_max_image f pos
  have large : b.card ≤ D * f c := by
    have eq : b.card = ∑ j, f j :=
      card_eq_sum_card_fiberwise (f := color) (fun _ _ => mem_univ _)
    rw [eq]
    simpa only [card_univ, colors, smul_eq_mul] using sum_le_card_nsmul univ f (f c) hc
  let w := b.filter fun z => color z = c
  have sub : w ⊆ b := filter_subset _ _
  refine ⟨w,mem_filter.mpr ⟨?_,?_,c,fun z hz => (mem_filter.mp hz).2⟩,sub⟩
  · exact mem_biUnion.mpr ⟨u,hu,mem_powerset.mpr (sub.trans hb)⟩
  · rw [mul_assoc]
    exact many.trans (Nat.mul_le_mul_left r large)

def allBad (bad : α → Set Ω) (w : Finset α) : Set Ω := ⋂ z ∈ w, bad z

/-- Finite intersection formula, only on sets of distinct sites of one colour.
There is no assumption of independence between different colour classes. -/
def ColorProduct (μ : Measure Ω) (bad : α → Set Ω) (color : α → κ) : Prop :=
  ∀ w : Finset α, (∃ c, ∀ z ∈ w, color z = c) →
    μ.real (allBad bad w) = ∏ z ∈ w, μ.real (bad z)

theorem rare_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {bad : α → Set Ω} {moves : α → Finset α} {color : α → κ}
    {D r : ℕ} (dpos : 0 < D) (fan : ∀ a, (moves a).card ≤ D)
    (prod : ColorProduct μ bad color)
    (small : ∀ z, μ.real (bad z) ≤ (1 / (4 * (D : ℝ)))^(r * D))
    (k : ℕ) (a : α) :
    μ.real (⋃ w ∈ certificates moves color r D k a, allBad bad w) ≤ (1/2 : ℝ)^k := by
  classical
  let q := 1 / (4 * (D : ℝ))
  have q0 : 0 ≤ q := by unfold q; positivity
  have q1 : q ≤ 1 := by
    have hd : (1 : ℝ) ≤ ↑D := by exact_mod_cast dpos
    exact (div_le_one (by positivity : 0 < 4 * (D : ℝ))).mpr (by linarith)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (q^k) ?_).trans ?_
  · intro w hw
    obtain ⟨_,large,mono⟩ := mem_filter.mp hw
    rw [prod w mono]
    calc
      _ ≤ ∏ _z ∈ w, q^(r * D) :=
        Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun z _ => small z)
      _ = q^(r * D * w.card) := by rw [prod_const, pow_mul q (r * D)]
      _ ≤ _ := pow_le_pow_of_le_one q0 q1 large
  · rw [nsmul_eq_mul]
    calc
      _ ≤ (((2 * D)^k : ℕ) : ℝ) * q^k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast certificate_count color fan r k a)
          (pow_nonneg q0 k)
      _ = (1/2 : ℝ)^k := by
        push_cast
        rw [← mul_pow]
        congr 1
        unfold q
        field_simp
        ring

/-- One almost-sure cutoff for all sufficiently long walks, including walks chosen
after looking at the random environment. -/
theorem ae_few {μ : Measure Ω} [IsProbabilityMeasure μ]
    {bad : α → Set Ω} {moves : α → Finset α} {color : α → κ}
    {D r : ℕ} (colors : Fintype.card κ = D)
    (dpos : 0 < D) (fan : ∀ a, (moves a).card ≤ D)
    (prod : ColorProduct μ bad color)
    (small : ∀ z, μ.real (bad z) ≤ (1 / (4 * (D : ℝ)))^(r * D))
    (a : α) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ footprints moves k a,
      ∀ b : Finset α, b ⊆ u → (∀ z ∈ b, ω ∈ bad z) → r * b.card < k := by
  let E := fun k => ⋃ w ∈ certificates moves color r D k a, allBad bad w
  have series : (∑' k, μ (E k)) ≠ ∞ := by
    have bound : ∀ k, μ (E k) ≤ ENNReal.ofReal ((1/2 : ℝ)^k) := by
      intro k
      rw [← ofReal_measureReal (μ := μ) (s := E k) (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (rare_bound dpos fan prod small k a)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun k => bound k))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem series] with ω h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N,fun k hk u hu b hb hbad => ?_⟩
  by_contra! many
  obtain ⟨w,hw,sub⟩ := find_certificate (color := color) colors dpos hu hb many
  exact hN k hk (Set.mem_iUnion₂.mpr ⟨w,hw,
    Set.mem_iInter₂.mpr (fun z hz => hbad z (sub hz))⟩)

#print axioms rare_bound
#print axioms ae_few
end PolygonTests
