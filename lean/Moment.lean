import Bridge
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Finite-box estimates with no first moment assumption on one edge.
We use a deterministic decomposition into 81 four-edge minima per step.
-/

open Filter MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace PolygonTests.Grid

def fourMin (t : Fin 4 → ℝ) := min (min (min (t 0) (t 1)) (t 2)) (t 3)

theorem measurable_fourMin : Measurable fourMin :=
  (((measurable_pi_apply 0).min (measurable_pi_apply 1)).min
    (measurable_pi_apply 2)).min (measurable_pi_apply 3)

/-- A bound on the second moment includes its finiteness. The real-valued
Bochner integral alone would return zero for nonintegrable functions. -/
def Second {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (B : ℝ) :=
  Integrable (fun ω => f ω ^ 2) μ ∧ (∫ ω, f ω ^ 2 ∂μ) ≤ B

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω}
  {f : Ω → ℝ} {B K : ℝ}

theorem Second.pull {g : Λ → ℝ} {p : Ω → Λ} {ν : Measure Λ}
    (bound : Second ν g B) (hp : Measurable p) (hg : Measurable g)
    (eq : μ.map p = ν) : Second μ (fun ω => g (p ω)) B := by
  subst ν
  have m := (hg.pow_const 2).aestronglyMeasurable (μ := μ.map p)
  refine ⟨(integrable_map_measure m hp.aemeasurable).mp bound.1,?_⟩
  have h := bound.2
  rw [integral_map hp.aemeasurable m] at h
  exact h

theorem Second.first [IsFiniteMeasure μ] (b : Second μ f B) (m : Measurable f) :
    Integrable f μ := by
  apply (b.1.add (integrable_const (1 : ℝ))).mono' m.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |f x| ≤ f x ^ 2 + 1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (f x + 1),sq_nonneg (f x - 1)]

theorem second_of_majorant {ι : Type} [Fintype ι] (a : ι → Ω → ℝ)
    (bound : ∀ i, Second μ (a i) K) (m : Measurable f)
    (major : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ ∑ i, a i ω) :
    Second μ f ((Fintype.card ι : ℝ)^2 * K) := by
  let N := (Fintype.card ι : ℝ)
  let G := fun ω => N * ∑ i, a i ω ^ 2
  have good (i : ι) (_ : i ∈ (univ : Finset ι)) :
      Integrable (fun ω => a i ω ^ 2) μ := (bound i).1
  have gi : Integrable G μ := (integrable_finsetSum _ good).const_mul N
  have lbs : ∀ᵐ ω ∂μ, f ω^2 ≤ G ω := by
    filter_upwards [major] with ω h
    apply (pow_le_pow_left₀ h.1 h.2 2).trans
    simpa only [card_univ] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => a i ω)
  have fi := gi.mono_nonneg (m.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) lbs
  refine ⟨fi,(integral_mono_ae fi gi lbs).trans ?_⟩
  unfold G
  rw [integral_const_mul,integral_finsetSum _ good,sq (Fintype.card ι : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := sum_le_card_nsmul (univ : Finset ι) (fun i => ∫ ω, a i ω^2 ∂μ) K
    (fun i _ => (bound i).2)
  simpa only [card_univ,nsmul_eq_mul] using h

/-- The four-minimum hypothesis is on four independent copies of just one marginal. -/
def FourMoment (ν : Measure Env) (K : ℝ) : Prop :=
  Second (Measure.infinitePi (fun _ : Fin 4 => ν.map (weights 0))) fourMin K

theorem selected_four {ν : Measure Env}
    (hi : iIndepFun weights ν) (same : ∀ e f, ν.map (weights e) = ν.map (weights f))
    (mom : FourMoment ν K) {q : Fin 4 → Edge} (inj : Function.Injective q) :
    Second ν (fun ω => fourMin (fun i => ω (q i))) K := by
  have h := hi.precomp (g := q) inj
  have m (i : Fin 4) := measurable_weights (q i)
  have eq := h.map_fun_eq_infinitePi_map m
  refine Second.pull (μ := ν) mom (p := fun (ω : Env) (i : Fin 4) => weights (q i) ω) (measurable_pi_iff.mpr m) measurable_fourMin ?_
  exact eq.trans (congrArg Measure.infinitePi (funext fun i => same (q i) 0))

/-- Clipping a sum of nonnegative terms never gives more than the sum of
the individually clipped terms. -/
theorem clipped {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ha : ∀ i, 0 ≤ a i) :
    min t (∑ i ∈ s, a i) ≤ ∑ i ∈ s, min t (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ht]
  | @insert i s fresh ih =>
    rw [sum_insert fresh,sum_insert fresh]
    apply le_trans _ (add_le_add_right ih (min t (a i)))
    have hs := sum_nonneg (s := s) (fun j _ => ha j)
    have hi := ha i
    simp only [min_def]
    split_ifs <;> linarith

structure Detour where
  direct : Edge
  top : Fin 3 → Edge
  bottom : Fin 3 → Edge
  outer : Fin 9 → Edge
  separate : ∀ i j k, Function.Injective ![direct,top i,bottom j,outer k]

abbrev Picks := Fin 3 × Fin 3 × Fin 9

namespace Detour
def select (s : Detour) (p : Picks) : Fin 4 → Edge :=
  ![s.direct,s.top p.1,s.bottom p.2.1,s.outer p.2.2]

def best (s : Detour) (ω : Env) : ℝ :=
  min (min (min (ω s.direct) (∑ i, ω (s.top i))) (∑ j, ω (s.bottom j))) (∑ k, ω (s.outer k))

def sample (s : Detour) (p : Picks) (ω : Env) := fourMin fun i => ω (s.select p i)

theorem bound (s : Detour) (ω : Env) (nn : ∀ e, 0 ≤ ω e) :
    s.best ω ≤ ∑ p, s.sample p ω := by
  unfold best
  have a := nn s.direct
  have b := sum_nonneg (s := univ) (fun i _ => nn (s.top i))
  have c := sum_nonneg (s := univ) (fun j _ => nn (s.bottom j))
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type_right (γ := ℝ) (α₁ := Fin 3) (α₂ := Fin 9)]
  apply le_trans (clipped _ _ _ (le_min (le_min a b) c) (fun _ => nn _))
  apply sum_le_sum
  intro k _
  rw [min_right_comm]
  apply le_trans (clipped _ _ _ (le_min (le_min a b) (nn _)) (fun _ => nn _))
  apply sum_le_sum
  intro j _
  rw [min_right_comm (ω s.direct), min_right_comm]
  apply le_trans (clipped _ _ _ (le_min (le_min a (nn _)) (nn _)) (fun _ => nn _))
  apply sum_le_sum
  intro i _
  change _ ≤ min (min (min (ω s.direct) (ω (s.top i))) (ω (s.bottom j))) (ω (s.outer k))
  exact le_of_eq (by simp only [min_assoc,min_comm,min_left_comm])
end Detour
end PolygonTests.Grid
