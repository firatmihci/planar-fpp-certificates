import Vertices

/-! Reduction to law-space, table and geometric inputs only. The lower event
and the upper expectations in the catalogue are those of finite lattice data.
No open-set, continuity, error-transfer or upper-comparison hypothesis remains
for the individual tests. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology Classical
noncomputable section
namespace PolygonTests.Grid

structure Model (Law W : Type) [TopologicalSpace Law] (K : ℝ) where
  env : Law → ProbabilityMeasure Env
  weak : Continuous env
  hK : 1 ≤ K
  indep : ∀ ν, iIndepFun weights (env ν)
  same : ∀ ν e f, (env ν : Measure Env).map (weights e) = (env ν : Measure Env).map (weights f)
  nn : ∀ ν, ∀ᵐ x ∂(env ν : Measure Env), ∀ e, 0 ≤ x e
  moment : ∀ ν, FourMoment (env ν) K
  M : Law → V → V → ℝ
  c : Law → ℝ
  gauge : ∀ ν, Gauge (M ν) (c ν)
  inv : ∀ ν x y v, M ν (x-v) (y-v) = M ν x y
  shape : ∀ ν, ShapeAtZero (env ν) weights (M ν)
  tables : ℕ → Finset Law
  round : ℕ → Law → Law
  member : ∀ n, 1 ≤ n → ∀ ν, round n ν ∈ tables n
  coupling : ∀ n, 1 ≤ n → ∀ ν, Close (env (round n ν)) (env ν) n K
  plan : W → Plan
  data : ℕ → Finset (W × ℕ)
  exhaust : ∀ w, ∀ᶠ n in atTop, w ∈ data n
  interior : ∀ r, 10 ≤ r → ∀ ν, ∃ w, (∀ v ∈ (plan w).verts, v.mean (env ν) < v.m) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, scaleDown r (plan w).H x y + 4 * ε * δ x y ≤ M ν x y

namespace Model
variable {Law W : Type} [TopologicalSpace Law] {K : ℝ} (I : Model Law W K)

theorem second (ν : Law) (b : Box) : Second (I.env ν) b.time (b.bound K^2) :=
  b.time_second I.hK (I.indep ν) (I.same ν) (I.nn ν) (I.moment ν)

def toInputs : Inputs Law W where
  env ν := I.env ν
  prob _ := inferInstance
  indep := I.indep
  same := I.same
  nn := I.nn
  M := I.M
  c := I.c
  gauge := I.gauge
  inv := I.inv
  shape := I.shape
  H w := (I.plan w).H
  d w := (I.plan w).d
  polygon w := (I.plan w).gauge
  trans w := (I.plan w).inv
  tables := I.tables
  round := I.round
  member := I.member
  coupling n hn ν := (I.coupling n hn ν).cheaper
  data := I.data
  exhaust := I.exhaust
  stable r w L := stable_lower I.env I.weak I.nn _ r (Nat.succ_pos L)
    (by unfold D; positivity)
  cost w ν := (I.plan w).cost (I.env ν)
  cost_open w t := isOpen_lt
    ((I.plan w).continuous_cost I.env I.weak I.nn I.second) continuous_const
  fee w := (I.plan w).fee K
  vanishes w := (I.plan w).fee_zero I.hK
  upperTest n w ν := (I.plan w).pass K n (I.env ν)
  enough _ _ w _ h := (I.plan w).enough h
  safe _ _ w _ h := (I.plan w).safe I.hK h
  transfer n hn w ν := (I.plan w).transfer I.hK hn (I.coupling n hn ν)
    (I.second _) (I.second ν)
  interior r hr ν := by
    obtain ⟨w,strict,gap⟩ := I.interior r hr ν
    exact ⟨w,((I.plan w).cost_iff _).mpr strict,gap⟩
  upper w ν h := (I.plan w).upper (I.indep ν) (I.same ν) (I.nn ν)
    (fun b => (I.second ν b).first b.time_cont.measurable) (I.shape ν)
    (I.gauge ν) (I.inv ν) h

theorem terminates [CompactSpace Law] {r : ℕ} (hr : 10 ≤ r) :
    ∀ᶠ n in atTop, I.toInputs.scheme.done r n :=
  I.toInputs.scheme.termination hr

end Model

/-- The index is k+3 to avoid any hypotheses for empty classes with K < 3.
Each fixed class is used at every resolution. -/
theorem refined_classification {Law : ℕ → Type} {W : Type}
    [∀ k, TopologicalSpace (Law k)] [∀ k, CompactSpace (Law k)]
    [∀ k, FirstCountableTopology (Law k)]
    (I : ∀ k, Model (Law k) W ((k : ℝ)+3)) (C : V → ℝ) :
    (∃ k, ∃ ν, (I k).M ν 0 = C) ↔
      ∃ k, ∀ r (hr : 10 ≤ r), ∃ H ∈ (I k).toInputs.scheme.catalogue r hr,
        Catalogue.Fits r C H :=
  exists_congr (fun k => (I k).toInputs.classification C)

#print axioms Model.terminates
#print axioms refined_classification
end PolygonTests.Grid
