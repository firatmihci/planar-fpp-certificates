import Moment
import Mathlib.Topology.Order.Lattice

/-! A finite box is represented by a finite family of simple edge sets.
The geometric certificate is a chain of steps with four alternatives per
step whose cheapest combined cost dominates the minimum over the family. -/
open Filter MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace PolygonTests.Grid

structure Family where
  edges : Finset Edge
  ec : 0 < edges.card
  paths : Finset (Finset Edge)
  available : paths.Nonempty
  inside : ∀ p ∈ paths, p ⊆ edges

def Family.time (b : Family) (x : Env) := b.paths.inf' b.available (fun p => ∑ e ∈ p, x e)

theorem Family.time_cont (b : Family) : Continuous b.time :=
  Continuous.finset_inf'_apply (f := fun (p : Finset Edge) (x : Env) => ∑ e ∈ p, x e)
    b.available (fun p _ => continuous_finsetSum p fun e _ => continuous_apply e)

theorem Family.time_nn (b : Family) {x : Env} (nn : ∀ e, 0 ≤ x e) : 0 ≤ b.time x :=
  le_inf' b.available _ fun _ _ => sum_nonneg (fun _ _ => nn _)

theorem Family.perturb (b : Family) {x y : Env} {d : ℝ}
    (hd : 0 ≤ d) (diff : ∀ e ∈ b.edges, y e ≤ x e + d) :
    b.time y ≤ b.time x + b.edges.card * d := by
  obtain ⟨p,hp,att⟩ := exists_mem_eq_inf' b.available (fun p => ∑ e ∈ p, x e)
  have sub := b.inside p hp
  unfold time
  rw [att]
  refine (inf'_le _ hp).trans ?_
  calc
    _ ≤ ∑ e ∈ p, (x e + d) := sum_le_sum (fun e he => diff e (sub he))
    _ = (∑ e ∈ p, x e) + p.card * d := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) hd) _

structure Box extends Family where
  steps : ℕ
  pos : 0 < steps
  chain : Fin steps → Detour
  detour : ∀ x : Env, (∀ e, 0 ≤ x e) → toFamily.time x ≤ ∑ i, (chain i).best x

def Box.bound (b : Box) (K : ℝ) := 81 * K * b.steps

theorem Box.bound_pos (b : Box) {K : ℝ} (hK : 1 ≤ K) : 0 < b.bound K := by
  unfold bound
  have := b.pos
  positivity

theorem Box.time_second (b : Box) {ν : Measure Env} {K : ℝ}
    (hK : 1 ≤ K) (hi : iIndepFun weights ν)
    (same : ∀ e f, ν.map (weights e) = ν.map (weights f))
    (nn : ∀ᵐ ω ∂ν, ∀ e, 0 ≤ weights e ω) (mom : FourMoment ν K) :
    Second ν b.time (b.bound K ^ 2) := by
  let f := fun p : Fin b.steps × Picks => (b.chain p.1).sample p.2
  have each (p : Fin b.steps × Picks) : Second ν (f p) K := by
    apply selected_four hi same mom (q := (b.chain p.1).select p.2)
    exact (b.chain p.1).separate p.2.1 p.2.2.1 p.2.2.2
  have major : ∀ᵐ ω ∂ν, 0 ≤ b.time ω ∧ b.time ω ≤ ∑ p, f p ω := by
    filter_upwards [nn] with ω nonneg
    refine ⟨b.time_nn nonneg, (b.detour ω nonneg).trans ?_⟩
    rw [Fintype.sum_prod_type]
    exact sum_le_sum (fun i _ => (b.chain i).bound ω nonneg)
  obtain ⟨h,upper⟩ := second_of_majorant f each b.time_cont.measurable major
  refine ⟨h,upper.trans ?_⟩
  have count : Fintype.card Picks = 81 := by decide
  rw [Fintype.card_prod,Fintype.card_fin,count,Nat.cast_mul,bound]
  calc
    _ ≤ ((b.steps : ℝ) * ↑(81 : ℕ))^2 * K^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ = _ := by push_cast; ring

theorem Box.time_first (b : Box) {ν : Measure Env} [IsProbabilityMeasure ν] {K : ℝ}
    (hK : 1 ≤ K) (hi : iIndepFun weights ν)
    (same : ∀ e f, ν.map (weights e) = ν.map (weights f))
    (nn : ∀ᵐ ω ∂ν, ∀ e, 0 ≤ weights e ω) (mom : FourMoment ν K) :
    Integrable b.time ν :=
  (b.time_second hK hi same nn mom).first b.time_cont.measurable

#print axioms Box.time_second
#print axioms Box.time_first
end PolygonTests.Grid
