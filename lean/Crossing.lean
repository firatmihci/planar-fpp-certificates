import Rare
import LastVisit

/-!
A deterministic walk with its time, norm of displacements, and integer distance.
The final theorem is simultaneous over every such walk for an environment.
G is the norm of the displacement, not the cost of the segment. The positive
quantity U is the cost scale c L. Time is cumulative along this particular walk.
-/

open Filter MeasureTheory Finset
open scoped Classical
namespace PolygonTests

variable {α Ω κ : Type} [DecidableEq α] [MeasurableSpace Ω]
  [Fintype κ] [DecidableEq κ]

structure Walk (moves : α → Finset α) (bad : α → Prop) (r L : ℕ) (U : ℝ) where
  N : ℕ
  cell : ℕ → α
  d : ℕ → ℕ → ℕ
  G : ℕ → ℕ → ℝ
  time : ℕ → ℝ
  diag : ∀ i, d i i = 0
  unitStep : ∀ i j, i ≤ j → j < N → d i (j+1) ≤ d i j + 1
  forward : ∀ i j, i ≤ j → j ≤ N → time i ≤ time j
  triangle : ∀ i j, i ≤ j → j ≤ N → G i N ≤ G i j + G j N
  jump : ∀ a i, a ≤ i → i ≤ N → cell i = cell a → G a i ≤ 2 * U
  reach : ∀ i b, i ≤ b → b ≤ N → d i b ≤ r * L →
    cell b ∈ moves (cell i) ∧ G i b ≤ 2 * r * U
  lower : ∀ i b, i < b → b ≤ N → d i b = r * L → r * U ≤ G i b
  good : ∀ i b, i < b → b ≤ N → d i b = r * L →
    (∀ j, i ≤ j → j < b → d i j < r * L) →
    ¬ bad (cell i) → G i b ≤ time b - time i

namespace Walk
variable {moves : α → Finset α} {bad : α → Prop} {r L : ℕ} {U : ℝ}

theorem account (p : Walk moves bad r L U)
    {a : ℕ} {xs : List α} (tr : Trace p.cell p.d p.N (r*L) a xs)
    (nd : xs.Nodup) :
    xs.toFinset ∈ footprints moves xs.length (p.cell a) ∧
    ∃ S : ℝ, xs.length * (r : ℝ) * U ≤ S ∧ S ≤ 2 * xs.length * (r : ℝ) * U ∧
      p.G a p.N ≤ S + 2 * xs.length * U + 2 * (1 + r) * U ∧
      S ≤ p.time p.N - p.time a + 2 * r * U * (xs.toFinset.filter bad).card := by
  induction tr with
  | @stop a i last close =>
    obtain ⟨ai,iN,same,_⟩ := last
    have h1 := p.triangle a i ai iN
    have h2 := p.jump a i ai iN same
    have h3 := (p.reach i p.N iN le_rfl (close _ iN le_rfl).le).2
    have h4 := p.forward a p.N (ai.trans iN) le_rfl
    refine ⟨by simp [footprints],0,?_⟩
    simp only [List.length_nil, Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero,
      List.toFinset_nil, filter_empty, card_empty]
    constructor
    · exact le_rfl
    constructor
    · exact le_rfl
    constructor <;> linarith
  | @step a i b rest last ib bN hit inside _ ih =>
    obtain ⟨ai,iN,same,_⟩ := last
    obtain ⟨fresh,tailnd⟩ := List.nodup_cons.mp nd
    have absent : p.cell a ∉ rest.toFinset := by simpa using fresh
    obtain ⟨member,S,slow,shigh,dist,cost⟩ := ih tailnd
    obtain ⟨move,upper⟩ := p.reach i b ib.le bN hit.le
    rw [same] at move
    have lo := p.lower i b ib bN hit
    have ta := p.forward a i ai iN
    have ti := p.forward i b ib.le bN
    have h1 := p.triangle a i ai iN
    have h2 := p.jump a i ai iN same
    have h3 := p.triangle i b ib.le bN
    simp only [List.toFinset_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨?_,p.G i b + S,by linarith,by linarith,by linarith,?_⟩
    · rw [footprints]
      exact mem_biUnion.mpr ⟨p.cell b,move,mem_image.mpr ⟨_,member,rfl⟩⟩
    · by_cases h : bad (p.cell a)
      · have nf : p.cell a ∉ rest.toFinset.filter bad := fun m => absent (mem_filter.mp m).1
        rw [filter_insert, ite_eq_left h, card_insert_of_notMem nf, Nat.cast_add, Nat.cast_one]
        linarith
      · have ok := p.good i b ib bN hit inside (by rwa [same])
        rw [filter_insert, ite_eq_right h]
        linarith

end Walk

/-- A single additive correction accommodates the terminal piece and every
walk shorter than the random cutoff. -/
theorem corrected_cost {r U k B K S G T : ℝ} (hr : 4 ≤ r) (hu : 0 ≤ U)
    (hk : 0 ≤ k) (hc : 0 ≤ K) (ht : 0 ≤ T)
    (lo : k * r * U ≤ S) (hi : S ≤ 2 * k * r * U)
    (dist : G ≤ S + 2 * k * U + 2 * (1 + r) * U)
    (cost : S ≤ T + 2 * r * U * B)
    (few : K ≤ k → r * B ≤ k) :
    (r-4) * G ≤ r * T + (r-4) * (2 * (K+1) * (1+r) * U) := by
  have rp : 0 < r := by linarith
  have r4 : 0 ≤ r-4 := by linarith
  by_cases many : K ≤ k
  · have loss := mul_le_mul_of_nonneg_right (few many) (show 0 ≤ r * U by positivity)
    have d : r * (G - 2 * (1 + r) * U) ≤ (r+2) * S := by
      linarith [mul_le_mul_of_nonneg_left dist rp.le]
    have t : (r-2) * S ≤ r * T := by
      linarith [mul_le_mul_of_nonneg_left cost rp.le]
    have s0 : 0 ≤ S := le_trans (by positivity) lo
    have main : (r-4) * (G - 2 * (1+r) * U) ≤ r * T := by
      apply le_of_mul_le_mul_left _ rp
      linarith [mul_le_mul_of_nonneg_left d r4, mul_le_mul_of_nonneg_left t rp.le]
    have padding : 0 ≤ (r-4) * (2 * K * (1+r) * U) := by positivity
    linarith
  · have short := mul_le_mul_of_nonneg_right (le_of_not_ge many)
        (show 0 ≤ 2 * (1+r) * U by positivity)
    have close : G ≤ 2 * (K+1) * (1+r) * U := by linarith
    exact (mul_le_mul_of_nonneg_left close r4).trans (le_add_of_nonneg_left (by positivity))

/-- Uniform lower estimate, conditional only on the finite colour product and
marginal bounds and the local geometric and time properties in Walk. -/
theorem ae_crossing {μ : Measure Ω} [IsProbabilityMeasure μ]
    {bad : α → Set Ω} {moves : α → Finset α} {color : α → κ}
    {D r L : ℕ} {U : ℝ} (hr : 4 ≤ r) (hL : 0 < L) (hU : 0 ≤ U)
    (colors : Fintype.card κ = D)
    (dpos : 0 < D) (fan : ∀ a, (moves a).card ≤ D)
    (prod : ColorProduct μ bad color)
    (small : ∀ z, μ.real (bad z) ≤ (1 / (4 * (D : ℝ)))^(r * D))
    (a : α) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ p : Walk moves (fun z => ω ∈ bad z) r L U,
      p.cell 0 = a →
        ((r : ℝ)-4) * p.G 0 p.N ≤ r * (p.time p.N - p.time 0) + C := by
  filter_upwards [ae_few colors dpos fan prod small a] with ω h
  obtain ⟨K,hK⟩ := h
  refine ⟨((r : ℝ)-4) * (2 * ((K : ℝ)+1) * (1+r) * U),fun p start => ?_⟩
  have pos : 0 < r*L := Nat.mul_pos (by omega) hL
  obtain ⟨xs,tr,nd,_⟩ := extract p.cell p.d p.N (r*L) p.diag p.unitStep pos 0 (by omega)
  obtain ⟨mem,S,lo,hi,dist,cost⟩ := p.account tr nd
  rw [start] at mem
  have ht := sub_nonneg.mpr (p.forward 0 p.N (by omega) le_rfl)
  refine corrected_cost (by exact_mod_cast hr) hU (by positivity) (by positivity)
    ht lo hi dist cost ?_
  intro many
  have many' : K ≤ xs.length := by exact_mod_cast many
  let b := xs.toFinset.filter fun z => ω ∈ bad z
  have few : r * b.card < xs.length :=
    hK _ many' _ mem b (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2)
  exact_mod_cast few.le

#print axioms Walk.account
#print axioms ae_crossing
end PolygonTests
