import Density

/-! Subadditivity for the infimum over arbitrary finite walks. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

abbrev timeTo (z : V) (x : Env) := passage weights x z

instance nonempty_code (z : V) : Nonempty (code z) := by
  obtain ⟨p,n,h,h0,hz⟩ := connected_all z
  exact ⟨⟨⟨n,fun i => edge (p i.val) (p (i.val+1))⟩,p,h,h0,hz,fun _ => rfl⟩⟩

variable {x : Env}

theorem time_nn (nn : ∀ e, 0 ≤ x e) (z : V) : 0 ≤ timeTo z x := by
  rw [timeTo,passage_eq]
  exact le_ciInf (fun _ => sum_nonneg (fun _ _ => nn _))

theorem time_first (nn : ∀ e, 0 ≤ x e) : timeTo 0 x = 0 := by
  apply le_antisymm _ (time_nn nn _)
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨p,m,_,_,_,rfl⟩
    exact sum_nonneg fun _ _ => nn _
  exact ⟨fun _ => 0,0,by simp [route],rfl,rfl,by simp [elapsed]⟩

theorem time_bound (nn : ∀ e, 0 ≤ x e) {z : V} (p : code z) :
    timeTo z x ≤ codeCost weights p x := by
  rw [timeTo,passage_eq]
  apply ciInf_le _ p
  refine ⟨0,?_⟩
  rintro _ ⟨_,rfl⟩
  exact sum_nonneg fun _ _ => nn _

theorem time_subadd (nn : ∀ e, 0 ≤ x e) (v z : V) :
    timeTo (v+z) x ≤ timeTo v x + timeTo z (shifted v x) := by
  unfold timeTo
  rw [← sub_le_iff_le_add',passage_eq weights z]
  apply le_ciInf
  intro s
  obtain ⟨p,route',h0,hz,e⟩ := s.property
  let f := fun y => passage weights x (y+v)
  have step : ∀ a b, adjacent a b → f b ≤ f a + weights (edge a b) (shifted v x) := by
    intro a b h
    have ab : adjacent (a+v) (b+v) := by
      simpa only [adjacent,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using h
    have h' := edge_relax (X := weights) (ω := x) nn ab
    rw [edge_add] at h'
    exact h'
  let q : Fin (s.val.1+1) → V := fun i => p i
  have h := telescope step (q := q) (fun j => route' j j.isLt)
  have a : q (Fin.last s.val.1) = z := hz
  have b : q 0 = 0 := h0
  unfold f at h
  rw [a,b,zero_add,add_comm z v] at h
  refine h.trans (le_of_eq (sum_congr rfl ?_))
  intro i _
  rw [e]
  rfl

theorem time_repeat (nn : ∀ e, 0 ≤ x e) (z : V) (n : ℕ) :
    timeTo (n • z) x ≤ ∑ j ∈ range n, timeTo z (shifted (j • z) x) := by
  induction n with
  | zero => simp [time_first nn]
  | succ n ih =>
    rw [succ_nsmul,sum_range_succ]
    exact (time_subadd nn _ _).trans (add_le_add_left ih _)

theorem city_shift (ν : ProbabilityMeasure ℝ) (v : V) :
    (city ν : Measure Env).map (shifted v) = city ν :=
  shifted_map (city_indep ν) (fun e f => (city_marginal ν e).trans (city_marginal ν f).symm) v

theorem city_pos {k : ℕ} (ν : Laws k) : ∀ᵐ x ∂(city ν.val : Measure Env), ∀ e, 0 ≤ x e :=
  city_nn ν.property.1

theorem measurable_time (z : V) : Measurable (timeTo z) :=
  measurable_passage measurable_weights z

end PolygonTests.Grid
