import Fans

/-! Uniform square bounds on a fixed ray. No moment of an individual
edge and no convergence theorem for time constants are needed. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

theorem second_shift {k : ℕ} (ν : Laws k) (v : V) {z : V} {B : ℝ}
    (b : Second (city ν.val) (timeTo z) B) :
    Second (city ν.val) (fun x => timeTo z (shifted v x)) B :=
  b.pull (measurable_shifted _) (measurable_time _) (city_shift _ _)

def budget (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (2:ℝ)^2 * (budget k n + (81:ℝ)^2 * (k+3))

theorem budget_pos (k n : ℕ) : 0 < budget k n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [budget]; positivity

theorem path_second (k : ℕ) {p : ℕ → V} {N : ℕ} (route' : route p N) (start : p 0 = 0) :
    ∀ ν : Laws k, Second (city ν.val) (timeTo (p N)) (budget k N) := by
  let C := (81:ℝ)^2 * (k+3)
  induction N with
  | zero =>
    rw [start]
    rw [budget]
    intro ν
    have eq : (fun x => timeTo 0 x ^ 2) =ᵐ[(city ν.val : Measure Env)] fun _ => (0:ℝ) := by
      filter_upwards [city_pos ν] with x nn
      simp [time_first nn]
    exact ⟨(integrable_const 0).congr eq.symm,by rw [integral_congr_ae eq]; simp⟩
  | succ n ih =>
    have bd := ih (fun j hj => route' j (by omega))
    let B := budget k n
    have bp : 0 < B := budget_pos _ _
    have cp : 0 < C := by unfold C; positivity
    let w := p (n+1) - p n
    have adj : adjacent 0 w := by
      have h := route' n (by omega)
      simp only [adjacent, w, Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at *
      omega
    rw [budget]
    intro ν
    let f (i : Fin 2) (x : Env) := if i = 0 then timeTo (p n) x else timeTo w (shifted (p n) x)
    have each (i) : Second (city ν.val) (f i) (B+C) := by
      by_cases e : i = 0
      · have hh := bd ν
        simpa [f,e] using (show Second (city ν.val) (timeTo (p n)) (B+C) from
          ⟨hh.1,hh.2.trans (le_add_of_nonneg_right cp.le)⟩)
      · have hh := second_shift ν (p n) (step_second k adj ν)
        have up : Second (city ν.val) (fun x => timeTo w (shifted (p n) x)) (B+C) :=
          ⟨hh.1,hh.2.trans (le_add_of_nonneg_left bp.le)⟩
        simpa [f,e] using up
    have major : ∀ᵐ x ∂(city ν.val : Measure Env), 0 ≤ timeTo (p (n+1)) x ∧
        timeTo (p (n+1)) x ≤ ∑ i, f i x := by
      filter_upwards [city_pos ν] with x nn
      refine ⟨time_nn nn _,?_⟩
      have v := time_subadd nn (p n) w
      rw [show p n + w = p (n+1) by unfold w; abel] at v
      simpa [Fin.sum_univ_two,f] using v
    simpa using second_of_majorant _ each (measurable_time _) major

theorem code_second (k : ℕ) {z : V} (s : code z) (ν : Laws k) :
    Second (city ν.val) (timeTo z) (budget k s.val.1) := by
  obtain ⟨p,r,h0,hz,_⟩ := s.property
  simpa only [hz] using path_second k r h0 ν

theorem time_second (k : ℕ) (z : V) :
    ∃ B : ℝ, 0 < B ∧ ∀ ν : Laws k, Second (city ν.val) (timeTo z) B := by
  obtain ⟨p⟩ := nonempty_code z
  exact ⟨_,budget_pos k p.val.1,code_second k p⟩

def per (z : V) (n : ℕ) (x : Env) := timeTo (n • z) x / n

theorem per_meas (z : V) (n : ℕ) : Measurable (per z n) :=
  (measurable_time _).div_const _

theorem ray_second {k : ℕ} (ν : Laws k) {z : V} {B : ℝ}
    (b : Second (city ν.val) (timeTo z) B) (n : ℕ) (hn : 0 < n) :
    Second (city ν.val) (per z n) B := by
  let f (i : Fin n) (x : Env) := timeTo z (shifted (i.val • z) x)
  have each (i : Fin n) : Second (city ν.val) (f i) B := second_shift ν _ b
  have major : ∀ᵐ x ∂(city ν.val : Measure Env), 0 ≤ timeTo (n • z) x ∧
      timeTo (n • z) x ≤ ∑ i, f i x := by
    filter_upwards [city_pos ν] with x nn
    exact ⟨time_nn nn _, by simpa only [sum_range] using time_repeat nn z n⟩
  obtain ⟨int,h⟩ := second_of_majorant _ each (measurable_time _) major
  rw [Fintype.card_fin] at h
  have np : (0:ℝ) < n := by exact_mod_cast hn
  unfold Second per
  simp_rw [div_pow]
  refine ⟨int.div_const _,?_⟩
  rw [integral_div,div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2),mul_comm]
  exact h

theorem average_le {k : ℕ} (ν : Laws k) (z : V) (n : ℕ) (hn : 0 < n) :
    (∫ x, per z n x ∂(city ν.val : Measure Env)) ≤
      ∫ x, timeTo z x ∂(city ν.val : Measure Env) := by
  obtain ⟨B,_,bd⟩ := time_second k z
  have ti := (bd ν).first (measurable_time _)
  have pi := (ray_second ν (bd ν) _ hn).first (per_meas z n)
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let T (j : ℕ) (x : Env) := timeTo z (shifted (j • z) x)
  have tv (j : ℕ) (_ : j ∈ range n) : Integrable (T j) (city ν.val) :=
    (second_shift ν _ (bd ν)).first ((measurable_time _).comp (measurable_shifted _))
  have eq (j : ℕ) : (∫ x, T j x ∂(city ν.val : Measure Env)) =
      ∫ x, timeTo z x ∂(city ν.val : Measure Env) := by
    have e := integral_map (μ := (city ν.val : Measure Env)) (measurable_shifted (j • z)).aemeasurable
      (measurable_time z).aestronglyMeasurable
    rw [city_shift] at e
    exact e.symm
  calc
    _ ≤ ∫ x, (∑ j ∈ range n, T j x) / (n : ℝ) ∂(city ν.val : Measure Env) := by
      apply integral_mono_ae pi ((integrable_finsetSum _ tv).div_const _)
      filter_upwards [city_pos ν] with x nn
      exact div_le_div_of_nonneg_right (time_repeat nn z n) np.le
    _ = _ := by
      rw [integral_div,integral_finsetSum _ tv]
      simp only [eq,sum_const,card_range,nsmul_eq_mul]
      field_simp

#print axioms time_second
#print axioms ray_second
end PolygonTests.Grid
