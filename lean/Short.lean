import Routes

/-! A finite, strict, open test for an upper bound in one direction. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

def Short {k : ℕ} (ν : Laws k) (z : V) (t : ℝ) : Prop :=
  ∃ (w : code z) (m H : ℕ), 0 < m ∧ 0 < H ∧
    ∃ (p : code (m • z)) (S : Finset (code (m • z))),
      (∫ x, tested m H p S x ∂(city ν.val : Measure Env)) + budget k w.val.1 / H < t

theorem short_open (k : ℕ) (z : V) (t : ℝ) : IsOpen {ν : Laws k | Short ν z t} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ν ⟨w,m,H,mp,hp,p,S,h⟩
  have c := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (tested m H p S)).comp (metropolis_weak k)).add_const (budget k w.val.1 / H)
  filter_upwards [(c.tendsto ν).eventually_lt_const h] with η lt
  exact ⟨w,m,H,mp,hp,p,S,lt⟩

theorem short_iff {k : ℕ} (ν : Laws k) {M : V → V → ℝ} {d : ℝ}
    (shape : ShapeAtZero (city ν.val) weights M) (norm : Gauge M d) (z : V) (t : ℝ) :
    Short ν z t ↔ M 0 z < t := by
  constructor
  · rintro ⟨w,m,H,mp,hp,p,S,h⟩
    have mpos : (0:ℝ) < m := by exact_mod_cast mp
    have hpos : (0:ℝ) < H := by exact_mod_cast hp
    have ray := ray_second ν (code_second k w ν) m mp
    have bound : M 0 z ≤ ∫ x, per z m x ∂(city ν.val : Measure Env) := by
      have b := shape_le_mean (ν := ν) shape norm (m • z)
      rw [norm.scale,mul_comm] at b
      unfold per
      rw [integral_div, le_div_iff₀ mpos]
      exact b
    refine lt_of_le_of_lt (bound.trans ?_) h
    have tr := (tested m H p S).integrable (city ν.val : Measure Env)
    have sq := ray.1.div_const (H:ℝ)
    calc
      _ ≤ ∫ x, tested m H p S x + per z m x ^ 2 / H ∂(city ν.val : Measure Env) := by
        apply integral_mono_ae (ray.first (per_meas z m)) (tr.add sq)
        filter_upwards [city_pos ν] with x nn
        change per z m x ≤ min (H:ℝ) (max 0 (walkMin p S x / m)) + per z m x ^2 / (H:ℝ)
        rw [← min_add_add_right]
        apply le_min
        · have b : per z m x - H ≤ per z m x ^ 2 / (H : ℝ) := by
            rw [le_div_iff₀ hpos]
            nlinarith [sq_nonneg (per z m x - H),sq_nonneg (per z m x)]
          linarith
        · exact le_trans ((div_le_div_of_nonneg_right (walkMin_ge p S nn) mpos.le).trans
            (le_max_right _ _)) (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := by
        rw [integral_add tr sq,integral_div]
        exact add_le_add_right (div_le_div_of_nonneg_right ray.2 hpos.le) _
  · intro h
    obtain ⟨w⟩ := nonempty_code z
    let B := budget k w.val.1
    have tiny : Tendsto (fun H : ℕ => B/H) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨H,hp,e⟩ := ((eventually_ge_atTop 1).and
      (tiny.eventually_lt_const (sub_pos.mpr h))).exists
    have nn := (mul_nonneg norm.pos.le (Nat.cast_nonneg _)).trans (norm.lower 0 z)
    have tl : trim H (M 0 z) ≤ M 0 z := (min_le_right _ _).trans (max_le nn le_rfl)
    have gap : trim H (M 0 z) < t - B/H := by linarith
    obtain ⟨m,mp,sm⟩ := ((eventually_ge_atTop 1).and
      ((ray_trim_limit (ν := ν) shape norm z H).eventually_lt_const gap)).exists
    obtain ⟨p⟩ := nonempty_code (m • z)
    obtain ⟨S,low⟩ := ((tested_limit ν z m H p).eventually_lt_const sm).exists
    exact ⟨w,m,H,mp,hp,p,S,lt_sub_iff_add_lt.mp low⟩

#print axioms short_iff
end PolygonTests.Grid
