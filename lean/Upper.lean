import Simple

/-! Upper comparison from actual paths in a finite edge family. No independence
between adjacent translated copies of the box is needed. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology
noncomputable section
namespace PolygonTests.Grid

def Family.serves (b : Family) (z : V) :=
  ∀ p ∈ b.paths, ∃ n : ℕ, ∃ q : Fin (n+1) → V,
    q 0 = 0 ∧ q (Fin.last n) = z ∧
    (∀ j : Fin n, adjacent (q j.castSucc) (q j.succ)) ∧
    Function.Injective (fun j : Fin n => edge (q j.castSucc) (q j.succ)) ∧
    p = univ.image (fun j : Fin n => edge (q j.castSucc) (q j.succ))

def shifted (v : V) (x : Env) : Env := fun e => x (translate v e)

theorem measurable_shifted (v : V) : Measurable (shifted v) :=
  measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)

theorem shifted_map {ν : Measure Env}
    (hi : iIndepFun weights ν) (same : ∀ e f, ν.map (weights e) = ν.map (weights f))
    (v : V) : ν.map (shifted v) = ν := by
  have inj : Function.Injective (translate v) := by
    intro x y he
    exact Prod.ext (add_right_cancel (congrArg Prod.fst he)) (add_right_cancel (congrArg Prod.snd he))
  have tr := (hi.precomp inj).map_fun_eq_infinitePi_map (fun e => measurable_weights (translate v e))
  apply tr.trans
  rw [show (Measure.infinitePi (fun i => ν.map (weights (translate v i)))) =
      Measure.infinitePi (fun i => ν.map (weights i)) from
      congrArg Measure.infinitePi (funext fun i => same (translate v i) i)]
  have orig := hi.map_fun_eq_infinitePi_map measurable_weights
  rw [← orig]
  exact Measure.map_id

theorem edge_add (x y v : V) : edge (x+v) (y+v) = translate v (edge x y) := by
  simpa only [add_sub_cancel_right] using (edge_sub (x+v) (y+v) v).symm

theorem Family.link {b : Family} {z : V} (hz : b.serves z) (v : V) {x : Env}
    (nn : ∀ e, 0 ≤ x e) :
    passage weights x (v+z) ≤ passage weights x v + b.time (shifted v x) := by
  obtain ⟨p,hp,eq⟩ := exists_mem_eq_inf' b.available (fun p => ∑ e ∈ p, shifted v x e)
  obtain ⟨n,q,h0,hz',adj,inj,he⟩ := hz p hp
  let f := fun y => passage weights x (y+v)
  have step : ∀ a b, adjacent a b → f b ≤ f a + weights (edge a b) (shifted v x) := by
    intro a b h
    have ab : adjacent (a+v) (b+v) := by
      simpa only [adjacent,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using h
    have sub := edge_relax (X := weights) (ω := x) nn ab
    rw [edge_add] at sub
    exact sub
  have bound := telescope step adj
  unfold f at bound
  rw [hz',h0,zero_add,add_comm z v] at bound
  unfold time
  rw [eq,he,sum_image inj.injOn,add_comm (passage weights x v),← sub_le_iff_le_add]
  exact bound

theorem Family.repeat_bound {b : Family} {z : V} (hz : b.serves z)
    {x : Env} (nn : ∀ e, 0 ≤ x e) (n : ℕ) :
    passage weights x (n • z) ≤ ∑ j ∈ range n, b.time (shifted (j • z) x) := by
  induction n with
  | zero =>
    rw [zero_smul,range_zero,sum_empty]
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨p,m,_,_,_,rfl⟩
      exact sum_nonneg fun _ _ => nn _
    exact ⟨fun _ => 0,0,by simp [route],rfl,rfl,by simp [elapsed]⟩
  | succ n ih =>
    rw [succ_nsmul,sum_range_succ]
    exact (Family.link hz _ nn).trans (add_le_add_left ih _)

theorem Family.upper {b : Family} {z : V} (hz : b.serves z)
    {ν : Measure Env} [IsProbabilityMeasure ν] (hi : iIndepFun weights ν)
    (same : ∀ e f, ν.map (weights e) = ν.map (weights f))
    (nn : ∀ᵐ x ∂ν, ∀ e, 0 ≤ x e) (int : Integrable b.time ν)
    {M : V → V → ℝ} {c : ℝ} (shape : ShapeAtZero ν weights M) (gauge : Gauge M c) :
    M 0 z ≤ ∫ x, b.time x ∂ν := by
  let m := M 0 z
  have mp : 0 ≤ m := le_trans (mul_nonneg gauge.pos.le (Nat.cast_nonneg _)) (gauge.lower _ _)
  let F := fun n : ℕ => fun x : Env => min m (max 0 (passage weights x (n • z) / n))
  have meas (n : ℕ) : AEStronglyMeasurable (F n) ν :=
    (measurable_const.min (measurable_const.max
      ((measurable_passage measurable_weights (n • z)).div_const (n : ℝ)))).aestronglyMeasurable
  have dom (n : ℕ) : ∀ᵐ x ∂ν, ‖F n x‖ ≤ m := by
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min mp (le_max_left _ _))]
    exact min_le_left _ _
  have converges : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 m) := by
    filter_upwards [shape_ray shape gauge z] with x h
    have l := (tendsto_const_nhds (x := m)).min ((tendsto_const_nhds (x := (0 : ℝ))).max h)
    rw [max_eq_right mp,min_self] at l
    exact l
  have limit := tendsto_integral_of_dominated_convergence (fun _ => m) meas
    (integrable_const _) dom converges
  rw [integral_const,probReal_univ,one_smul] at limit
  apply le_of_tendsto limit
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  let T := fun j : ℕ => fun x => b.time (shifted (j • z) x)
  have ti (j : ℕ) (_ : j ∈ range n) : Integrable (T j) ν := by
    have i : Integrable b.time (ν.map (shifted (j • z))) := by rwa [shifted_map hi same]
    exact i.comp_measurable (measurable_shifted _)
  have ti_eq (j : ℕ) : (∫ x, T j x ∂ν) = ∫ x, b.time x ∂ν := by
    have eq := integral_map (μ := ν) (measurable_shifted (j • z)).aemeasurable
      b.time_cont.measurable.aestronglyMeasurable
    rw [shifted_map hi same] at eq
    exact eq.symm
  calc
    _ ≤ ∫ x, (∑ j ∈ range n, T j x) / (n : ℝ) ∂ν := by
      apply integral_mono_ae (Integrable.of_bound (meas n) m (dom n))
        ((integrable_finsetSum _ ti).div_const _)
      filter_upwards [nn] with x h
      refine le_trans (min_le_right _ _) (max_le ?_ ?_)
      · exact div_nonneg (sum_nonneg (fun j _ => b.time_nn (fun e => h (translate (j • z) e)))) np.le
      · exact div_le_div_of_nonneg_right (Family.repeat_bound hz h n) np.le
    _ = _ := by
      rw [integral_div,integral_finsetSum _ ti]
      simp only [ti_eq,sum_const,card_range,nsmul_eq_mul]
      field_simp

#print axioms Family.upper
end PolygonTests.Grid
