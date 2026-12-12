import Upper

/-! Concrete upper tests for polygons. A rational polygon is represented by
integer targets z and positive denominators m. Clearing denominators in
a boundary interpolation gives the finite certificate span. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology Classical
noncomputable section
namespace PolygonTests.Grid

structure Vertex where
  z : V
  m : ℕ
  pos : 0 < m
  box : Box
  path : box.serves z

structure Plan where
  H : V → V → ℝ
  d : ℝ
  gauge : Gauge H d
  inv : ∀ x y v, H (x-v) (y-v) = H x y
  verts : Finset Vertex
  ne : verts.Nonempty
  span : ∀ z : V, ∃ a : ℕ, 0 < a ∧ ∃ k : Vertex → ℕ,
    a • z = ∑ v ∈ verts, k v • v.z ∧
    (∑ v ∈ verts, (k v : ℝ) * v.m) ≤ (a : ℝ) * H 0 z

def Vertex.mean (v : Vertex) (ν : Measure Env) := ∫ x, v.box.time x ∂ν

namespace Plan
variable (P : Plan)

def cost (ν : Measure Env) : ℝ := P.verts.sup' P.ne (fun v => v.mean ν - v.m)

def fee (K : ℝ) (n : ℕ) : ℝ := P.verts.sup' P.ne (fun v => v.box.fee K n)

def pass (K : ℝ) (n : ℕ) (ν : Measure Env) : Prop :=
  ∀ v ∈ P.verts, v.mean ν + v.box.fee K n < v.m

theorem cost_iff (ν : Measure Env) : P.cost ν < 0 ↔ ∀ v ∈ P.verts, v.mean ν < v.m := by
  simp only [cost,sup'_lt_iff,sub_lt_zero]

theorem fee_zero {K : ℝ} (hK : 1 ≤ K) : Tendsto (P.fee K) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro t ht
    obtain ⟨v,hv⟩ := P.ne
    exact Eventually.of_forall fun n => ht.trans_le
      ((v.box.fee_nn hK n).trans (le_sup' (fun w : Vertex => w.box.fee K n) hv))
  · intro t ht
    have small : ∀ᶠ n in atTop, ∀ v ∈ P.verts, v.box.fee K n < t :=
      P.verts.eventually_all.mpr (fun v _ => (v.box.fee_vanishes K).eventually_lt_const ht)
    exact small.mono fun _ h => (sup'_lt_iff P.ne).mpr h

theorem enough {K : ℝ} {n : ℕ} {ν : Measure Env} (h : P.cost ν + P.fee K n < 0) :
    P.pass K n ν := by
  intro v hv
  have a : v.mean ν - v.m ≤ P.cost ν := le_sup' (fun w : Vertex => w.mean ν - w.m) hv
  have b : v.box.fee K n ≤ P.fee K n := le_sup' (fun w : Vertex => w.box.fee K n) hv
  linarith

theorem safe {K : ℝ} {n : ℕ} {ν : Measure Env} (hK : 1 ≤ K) (h : P.pass K n ν) :
    P.cost ν < 0 := by
  apply (P.cost_iff _).mpr
  intro v hv
  exact lt_of_le_of_lt (le_add_of_nonneg_right (v.box.fee_nn hK n)) (h v hv)

theorem transfer {K : ℝ} {n : ℕ} {η ν : Measure Env} [IsProbabilityMeasure η]
    (hK : 1 ≤ K) (hn : 1 ≤ n) (close : Close η ν n K)
    (cheap : ∀ b : Box, Second η b.time (b.bound K ^ 2))
    (orig : ∀ b : Box, Second ν b.time (b.bound K ^ 2)) (h : P.pass K n η) :
    P.cost ν < 0 := by
  apply (P.cost_iff _).mpr
  intro v hv
  exact lt_of_le_of_lt (v.box.transfer hK hn close
    ((cheap _).first v.box.time_cont.measurable) (orig _)) (h v hv)

theorem continuous_cost {Law : Type} [TopologicalSpace Law]
    {K : ℝ} (env : Law → ProbabilityMeasure Env) (weak : Continuous env)
    (nn : ∀ ν, ∀ᵐ x ∂(env ν : Measure Env), ∀ e, 0 ≤ x e)
    (mom : ∀ ν (b : Box), Second (env ν) b.time (b.bound K^2)) :
    Continuous (fun ν => P.cost (env ν)) := by
  apply Continuous.finset_sup'_apply (f := fun (v : Vertex) (ν : Law) => v.mean (env ν) - v.m)
  exact fun v _ => (continuous_box_mean _ _ weak nn (fun ν => mom ν v.box)).sub continuous_const

theorem upper {ν : Measure Env} [IsProbabilityMeasure ν] (hi : iIndepFun weights ν)
    (same : ∀ e f, ν.map (weights e) = ν.map (weights f))
    (nn : ∀ᵐ x ∂ν, ∀ e, 0 ≤ x e) (int : ∀ b : Box, Integrable b.time ν)
    {M : V → V → ℝ} {c : ℝ} (shape : ShapeAtZero ν weights M) (gauge : Gauge M c)
    (inv : ∀ x y v, M (x-v) (y-v) = M x y)
    (test : P.cost ν < 0) (z : V) : M 0 z ≤ P.H 0 z := by
  have sub (x y : V) : M 0 (x+y) ≤ M 0 x + M 0 y := by
    have h := inv x (x+y) x
    rw [sub_self,add_sub_cancel_left] at h
    exact (gauge.tri 0 x (x+y)).trans (by rw [h])
  obtain ⟨a,ap,k,eq,price⟩ := P.span z
  have sum_bound (s : Finset Vertex) :
      M 0 (∑ v ∈ s, k v • v.z) ≤ ∑ v ∈ s, (k v : ℝ) * M 0 v.z := by
    induction s using Finset.induction_on with
    | empty =>
      have zero := gauge.scale 0 (0 : V)
      simp only [sum_empty,zero_smul,Nat.cast_zero,zero_mul] at *
      exact zero.le
    | @insert v s hv ih =>
      rw [sum_insert hv,sum_insert hv]
      apply (sub _ _).trans
      rw [gauge.scale]
      exact add_le_add_right ih _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < a by exact_mod_cast ap)
  rw [← gauge.scale,eq]
  refine (sum_bound P.verts).trans ((sum_le_sum ?_).trans price)
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Family.upper v.path hi same nn (int _) shape gauge).trans
    (((P.cost_iff _).mp test v hv).le)

#print axioms Plan.upper
end Plan
end PolygonTests.Grid
