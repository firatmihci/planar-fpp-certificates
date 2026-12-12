import Catalogue
import Criterion

/-!
The conditional catalogue theorem using the actual fast-box events on ℤ².
It derives the lower tests and the order of limiting gauges. Only the hypotheses
in Inputs, including the shape theorem, remain to be supplied for D_K.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology Classical
noncomputable section

namespace PolygonTests.Grid

abbrev Env := Edge → ℝ
def weights (e : Edge) (ω : Env) : ℝ := ω e

theorem measurable_weights (e : Edge) : Measurable (weights e) := measurable_pi_apply e

/-- The cheaper realization is the first coordinate. -/
def Cheaper (η ν : Measure Env) : Prop :=
  ∃ π : Measure (Env × Env), π.map Prod.fst = η ∧ π.map Prod.snd = ν ∧
    ∀ᵐ pair ∂π, ∀ e, pair.1 e ≤ pair.2 e

theorem fast_mono {x y : Env} (le : ∀ e, x e ≤ y e)
    {g : V → V → ℝ} {r L : ℕ} (h : y ∈ fastSet g r L) : x ∈ fastSet g r L := by
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨q,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨ok,low⟩ := Set.mem_iUnion.mp h
  refine Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨ok,?_⟩⟩⟩
  exact le_trans (sum_le_sum (fun _ _ => le _)) low

theorem Cheaper.event {η ν : Measure Env} [IsProbabilityMeasure η] (h : Cheaper η ν)
    (g : V → V → ℝ) (r L : ℕ) :
    ν.real (fastSet g r L) ≤ η.real (fastSet g r L) := by
  obtain ⟨π,hη,hν,le⟩ := h
  apply ENNReal.toReal_mono (measure_ne_top η _)
  rw [← hη,← hν,Measure.map_apply measurable_fst (measurable_fastSet _ _ _),
      Measure.map_apply measurable_snd (measurable_fastSet _ _ _)]
  apply measure_mono_ae
  filter_upwards [le] with pair le'
  exact fun y => fast_mono le' y

structure Inputs (Law W : Type) [TopologicalSpace Law] where
  env : Law → Measure Env
  prob : ∀ ν, IsProbabilityMeasure (env ν)
  indep : ∀ ν, iIndepFun weights (env ν)
  same : ∀ ν e f, (env ν).map (weights e) = (env ν).map (weights f)
  nn : ∀ ν, ∀ᵐ ω ∂(env ν), ∀ e, 0 ≤ weights e ω
  M : Law → V → V → ℝ
  c : Law → ℝ
  gauge : ∀ ν, Gauge (M ν) (c ν)
  inv : ∀ ν x y v, M ν (x-v) (y-v) = M ν x y
  shape : ∀ ν, ShapeAtZero (env ν) weights (M ν)
  H : W → V → V → ℝ
  d : W → ℝ
  polygon : ∀ w, Gauge (H w) (d w)
  trans : ∀ w x y v, H w (x-v) (y-v) = H w x y
  tables : ℕ → Finset Law
  round : ℕ → Law → Law
  member : ∀ n, 1 ≤ n → ∀ ν, round n ν ∈ tables n
  coupling : ∀ n, 1 ≤ n → ∀ ν, Cheaper (env (round n ν)) (env ν)
  data : ℕ → Finset (W × ℕ)
  exhaust : ∀ w, ∀ᶠ n in atTop, w ∈ data n
  stable : ∀ r w L, IsOpen {ν | (env ν).real (fastSet (scaleDown r (H w)) r (L+1)) <
      (1 / (4 * (D r : ℝ)))^(r * D r)}
  cost : W → Law → ℝ
  cost_open : ∀ w t, IsOpen {ν | cost w ν < t}
  fee : W → ℕ → ℝ
  vanishes : ∀ w, Tendsto (fee w) atTop (𝓝 0)
  upperTest : ℕ → W → Law → Prop
  enough : ∀ n, 1 ≤ n → ∀ w η, cost w η + fee w n < 0 → upperTest n w η
  safe : ∀ n, 1 ≤ n → ∀ w η, upperTest n w η → cost w η < 0
  transfer : ∀ n, 1 ≤ n → ∀ w ν, upperTest n w (round n ν) → cost w ν < 0
  interior : ∀ r, 10 ≤ r → ∀ ν, ∃ w, cost w ν < 0 ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ x y, scaleDown r (H w) x y + 4 * ε * δ x y ≤ M ν x y
  upper : ∀ w ν, cost w ν < 0 → ∀ z, M ν 0 z ≤ H w 0 z

namespace Inputs
variable {Law W : Type} [TopologicalSpace Law] (I : Inputs Law W)

theorem order {η ν : Law} (h : Cheaper (I.env η) (I.env ν)) :
    ∀ z, I.M η 0 z ≤ I.M ν 0 z := by
  let := I.prob η
  let := I.prob ν
  have comp (u : Law) : (∀ z, I.M η 0 z ≤ I.M u 0 z) ↔ BoxTests (I.env u) weights (I.M η) := by
    let := I.prob u
    exact box_iff (I.indep u) measurable_weights (I.same u) (I.nn u) (I.shape u)
      (I.gauge u) (I.inv u) (I.gauge η) (I.inv η)
  apply (comp ν).mpr
  intro r hr
  obtain ⟨L,hL,low⟩ := (comp η).mp (fun _ => le_rfl) r hr
  exact ⟨L,hL,lt_of_le_of_lt (h.event _ r L) low⟩

def scheme : Catalogue.Scheme Law (W × ℕ) V where
  shape ν := I.M ν 0
  poly w := I.H w.1 0
  poly_nn w z := le_trans (mul_nonneg (I.polygon w.1).pos.le (Nat.cast_nonneg _))
    ((I.polygon w.1).lower 0 z)
  grid := I.tables
  round := I.round
  covered := I.member
  mono n hn ν := I.order (I.coupling n hn ν)
  data := I.data
  exhaust := I.exhaust
  low r w ν := (I.env ν).real (fastSet (scaleDown r (I.H w.1)) r (w.2+1)) <
    (1 / (4 * (D r : ℝ)))^(r * D r)
  low_open r w := I.stable r w.1 w.2
  cost w := I.cost w.1
  cost_open w := I.cost_open w.1
  fee w := I.fee w.1
  vanishes w := I.vanishes w.1
  upperTest n w := I.upperTest n w.1
  enough n hn w := I.enough n hn w.1
  safe n hn w := I.safe n hn w.1
  transfer n hn w := I.transfer n hn w.1
  strict r hr ν := by
    let := I.prob ν
    obtain ⟨w,cost,ε,ep,gap⟩ := I.interior r hr ν
    have small := fast_vanish (I.indep ν) measurable_weights (I.same ν) (I.nn ν)
      (I.shape ν) (I.gauge ν) (I.inv ν) ep gap (show 0 < r by omega)
    have target : (0 : ℝ) < (1 / (4 * (D r : ℝ)))^(r * D r) := by unfold D; positivity
    obtain ⟨L,hL,ok⟩ := ((eventually_ge_atTop 1).and
      (small.eventually_lt_const target)).exists
    cases L with
    | zero => omega
    | succ L => exact ⟨(w,L),ok,cost⟩
  lower r hr w ν low z := by
    let := I.prob ν
    have inv : ∀ x y v, scaleDown r (I.H w.1) (x-v) (y-v) =
        scaleDown r (I.H w.1) x y := by
      intro x y v
      unfold scaleDown
      rw [I.trans]
    exact one_box_lower (I.indep ν) measurable_weights (I.same ν) (I.nn ν)
      (smaller_gauge hr (I.polygon w.1)) inv (by omega) (Nat.succ_pos w.2)
      low.le z (shape_ray (I.shape ν) (I.gauge ν) z)
  upper w := I.upper w.1

theorem classification [CompactSpace Law] [FirstCountableTopology Law] (C : V → ℝ) :
    (∃ ν, I.M ν 0 = C) ↔ ∀ r (hr : 10 ≤ r), ∃ H ∈ I.scheme.catalogue r hr,
      Catalogue.Fits r C H :=
  I.scheme.characterization C

#print axioms order
#print axioms classification
end Inputs

theorem conditional_classification {Law : ℕ → Type} {W : Type}
    [∀ k, TopologicalSpace (Law k)] [∀ k, CompactSpace (Law k)]
    [∀ k, FirstCountableTopology (Law k)] (I : ∀ k, Inputs (Law k) W) (C : V → ℝ) :
    (∃ k, 3 ≤ k ∧ ∃ ν, (I k).M ν 0 = C) ↔
      ∃ k, 3 ≤ k ∧ ∀ r (hr : 10 ≤ r), ∃ H ∈ (I k).scheme.catalogue r hr,
        Catalogue.Fits r C H :=
  Catalogue.fixed_class (fun k => (I k).scheme) C

#print axioms conditional_classification
end PolygonTests.Grid
