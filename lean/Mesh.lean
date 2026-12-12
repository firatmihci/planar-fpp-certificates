import Quantile

/-! The finite alphabet and integer cumulative probabilities of Section 8. -/
open Filter MeasureTheory Topology Set
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

structure Mesh (K : ℝ) (n : ℕ) where
  J : ℕ
  N : ℕ
  hK : 3 ≤ K
  hn : 1 ≤ n
  jn : n ≤ J
  np : 0 < N
  cap : J * (1 / (K * n)) = K * (n:ℝ)^4
  mass : ∃ a : ℕ, (a : ℝ) = (1/2 - 1/K) * N
  error : (J : ℝ) * (1/N) ≤ 1/(n : ℝ)^2

def mesh (k n : ℕ) (hn : 1 ≤ n) : Mesh ((k:ℝ)+3) n := by
  let A := k+3
  let J := A^2*n^5
  have hp : 0 < A := by unfold A; omega
  have jp : 0 < J := by unfold J; positivity
  have na : (A : ℝ) = (k:ℝ)+3 := by unfold A; push_cast; rfl
  refine ⟨J,2*A*J*n^2,by linarith [Nat.cast_nonneg (α := ℝ) k],hn,?_,by positivity,?_,?_,?_⟩
  · have l : n ≤ n^5 := by simpa using pow_le_pow_right₀ hn (show 1 ≤ 5 by decide)
    exact l.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · unfold J
    push_cast
    rw [na]
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  · refine ⟨(k+1)*J*n^2,?_⟩
    push_cast
    rw [na]
    field_simp
    ring
  · push_cast
    have : (0:ℝ) < n := by exact_mod_cast hn
    have one : (1:ℝ) ≤ A := by exact_mod_cast hp
    field_simp
    nlinarith

namespace Mesh
variable {K : ℝ} {n : ℕ} (g : Mesh K n)

abbrev Code := Fin g.J → Fin (g.N+1)

def cut (c : g.Code) (i : Fin g.J) : ℝ := (c i).val / (g.N : ℝ)

def rank (c : g.Code) (u : ℝ) : ℕ :=
  Finset.univ.sup (fun i => if g.cut c i < u then i.val+1 else 0)

def rate (c : g.Code) (u : ℝ) := (g.rank c u : ℝ) * (1/(K*n))

include g in
theorem step_pos : 0 < 1/(K*(n:ℝ)) := by
  have := g.hK
  have h : 0 < K := by linarith
  have := g.hn
  positivity

theorem rank_bound (c : g.Code) (u : ℝ) : g.rank c u ≤ g.J := by
  apply Finset.sup_le
  intro i _
  split
  · exact i.isLt
  · exact Nat.zero_le _

theorem rank_lower {c : g.Code} {u : ℝ} {i : Fin g.J} (h : g.cut c i < u) :
    i.val + 1 ≤ g.rank c u :=
  Finset.le_sup_of_le (Finset.mem_univ i) (by simp [h])

theorem rank_choice (c : g.Code) (u : ℝ) (h : 0 < g.rank c u) :
    ∃ i : Fin g.J, g.cut c i < u ∧ g.rank c u = i.val+1 := by
  obtain ⟨i,_,hi⟩ := (Finset.le_sup_iff h).mp (le_refl (g.rank c u))
  split at hi
  · rename_i lt
    exact ⟨i,lt,le_antisymm hi (g.rank_lower lt)⟩
  · exact False.elim (h.not_ge hi)

theorem rate_meas (c : g.Code) : Measurable (g.rate c) := by
  apply Monotone.measurable
  intro u v h
  apply mul_le_mul_of_nonneg_right _ g.step_pos.le
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro i _
  split
  · rename_i lt
    exact g.rank_lower (lt.trans_le h)
  · exact Nat.zero_le _

def table (c : g.Code) : ProbabilityMeasure ℝ :=
  ⟨uniformDraw.map (g.rate c),⟨by rw [Measure.map_apply (g.rate_meas c) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩⟩

def atLevel (ν : ProbabilityMeasure ℝ) (i : Fin g.J) :=
  (ν : Measure ℝ).real (Iio (((i.val+1 : ℕ) : ℝ) * (1/(K*n))))

def encode (ν : ProbabilityMeasure ℝ) : g.Code := fun i =>
  ⟨⌈g.atLevel ν i * g.N⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr (by
    have b : g.atLevel ν i ≤ 1 := measureReal_le_one
    simpa using mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) g.N)))⟩

theorem cut_ceiling (ν : ProbabilityMeasure ℝ) (i : Fin g.J) :
    g.atLevel ν i ≤ g.cut (g.encode ν) i ∧
    g.cut (g.encode ν) i ≤ g.atLevel ν i + 1/g.N := by
  have p : (0:ℝ) < g.N := by exact_mod_cast g.np
  have nn : 0 ≤ g.atLevel ν i := measureReal_nonneg
  unfold cut encode
  constructor
  · exact (le_div_iff₀ p).mpr (Nat.le_ceil _)
  · rw [div_le_iff₀ p, add_mul, div_mul_cancel₀ _ p.ne']
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ g.atLevel ν i * g.N)).le

theorem rate_le {ν : ProbabilityMeasure ℝ} {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (nn : 0 ≤ quant ν u) : g.rate (g.encode ν) u ≤ quant ν u := by
  rcases (Nat.zero_le (g.rank (g.encode ν) u)).eq_or_lt with h|h
  · simpa [rate,← h] using nn
  obtain ⟨i,lt,eq⟩ := g.rank_choice _ _ h
  unfold rate
  rw [eq]
  exact le_of_not_gt fun e => lt.not_ge ((quant_below hu e).trans (g.cut_ceiling ν i).1)

end Mesh
end PolygonTests.Grid
