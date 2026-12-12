import OneBox

/-! From the classical shape theorem at zero to uniform tail bounds for
a single moving start. No rate in the shape theorem is assumed. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology
namespace PolygonTests.Grid

variable {Ω : Type} {X : Edge → Ω → ℝ}

def code (x : V) := {s : Σ n : ℕ, Fin n → Edge //
    ∃ p : ℕ → V, route p s.1 ∧ p 0 = 0 ∧ p s.1 = x ∧
      ∀ i : Fin s.1, s.2 i = edge (p i) (p (i.val+1))}

instance (x : V) : Countable (code x) := by unfold code; infer_instance

noncomputable def codeCost {x : V} (X : Edge → Ω → ℝ) (s : code x) (ω : Ω) :=
  ∑ i, X (s.val.2 i) ω

theorem passage_eq (X : Edge → Ω → ℝ) (x : V) (ω : Ω) :
    passage X ω x = ⨅ s : code x, codeCost X s ω := by
  unfold passage iInf
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨p,n,h,h0,hx,rfl⟩
    refine ⟨⟨⟨n,fun i => edge (p i.val) (p (i.val+1))⟩,p,h,h0,hx,fun _ => rfl⟩,?_⟩
    unfold elapsed
    rw [Finset.sum_range]
    rfl
  · rintro ⟨s,rfl⟩
    obtain ⟨p,h,h0,hx,e⟩ := s.property
    refine ⟨p,s.val.1,h,h0,hx,?_⟩
    unfold codeCost elapsed
    rw [Finset.sum_range]
    exact sum_congr rfl (fun i _ => by rw [e i])

theorem measurable_passage [MeasurableSpace Ω] (hm : ∀ e, Measurable (X e)) (x : V) :
    Measurable fun ω => passage X ω x := by
  simp_rw [passage_eq]
  exact Measurable.iInf fun s => Finset.measurable_fun_sum _ (fun _ _ => hm _)

theorem edge_relax {ω : Ω} (nn : ∀ e, 0 ≤ X e ω) {x y : V} (s : adjacent x y) :
    passage X ω y ≤ passage X ω x + X (edge x y) ω := by
  rw [← sub_le_iff_le_add]
  apply le_csInf
  · obtain ⟨p,n,h,h0,hx⟩ := connected_all x
    exact ⟨_,p,n,h,h0,hx,rfl⟩
  rintro _ ⟨p,n,hp,h0,hx,rfl⟩
  let q := fun j => if j ≤ n then p j else y
  have hq : route q (n+1) := by
    intro j hj
    by_cases h : j = n
    · subst j
      simpa [q,hx] using s
    · have a : j < n := by omega
      simpa [q,a.le,a] using hp j a
  rw [sub_le_iff_le_add]
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨p',n',_,_,_,rfl⟩
    exact sum_nonneg fun _ _ => nn _
  refine ⟨q,n+1,hq,by simp [q,h0],by simp [q],?_⟩
  unfold elapsed
  rw [sum_range_succ]
  congr 1
  · exact sum_congr rfl (fun j hj => by
      have h := mem_range.mp hj
      simp [q,h.le,h])
  · simp [q,hx]

/-- A potential is a lower bound for path costs. -/
theorem telescope {X : Edge → Ω → ℝ} {ω : Ω} {f : V → ℝ}
    (h : ∀ x y, adjacent x y → f y ≤ f x + X (edge x y) ω)
    {n : ℕ} {q : Fin (n+1) → V} (step : ∀ j : Fin n, adjacent (q j.castSucc) (q j.succ)) :
    f (q (Fin.last n)) - f (q 0) ≤ ∑ j : Fin n, X (edge (q j.castSucc) (q j.succ)) ω := by
  have eq := (Fin.sum_univ_castSucc (fun i => f (q i))).symm.trans
    (Fin.sum_univ_succ (fun i => f (q i)))
  calc
    _ = ∑ j : Fin n, (f (q j.succ) - f (q j.castSucc)) := by
      rw [sum_sub_distrib]
      linarith
    _ ≤ _ := sum_le_sum (fun j _ => by linarith [h _ _ (step j)])

def shift (X : Edge → Ω → ℝ) (v : V) : Edge → Ω → ℝ := fun e => X (translate v e)

theorem anchored {ω : Ω} (nn : ∀ e, 0 ≤ X e ω) (v x y : V) (h : adjacent x y) :
    passage (shift X v) ω (y-v) ≤ passage (shift X v) ω (x-v) + X (edge x y) ω := by
  have step : adjacent (x-v) (y-v) := by
    simpa only [adjacent,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] using h
  have r := edge_relax (X := shift X v) (ω := ω) (fun _ => nn _) step
  simpa only [shift,edge_sub] using r

def deviation (X : Edge → Ω → ℝ) (M : V → V → ℝ) (ε : ℝ) (k : ℕ) : Set Ω :=
  {ω | ∃ x, ε * δ 0 x + k < |passage X ω x - M 0 x|}

def ShapeAtZero [MeasurableSpace Ω] (μ : Measure Ω) (X : Edge → Ω → ℝ) (M : V → V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ x, |passage X ω x - M 0 x| ≤ ε * δ 0 x + k

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {M : V → V → ℝ}

theorem measurable_deviation (hm : ∀ e, Measurable (X e)) (M : V → V → ℝ) (ε : ℝ) (k : ℕ) :
    MeasurableSet (deviation X M ε k) := by
  have eq : deviation X M ε k = ⋃ x, {ω | ε * δ 0 x + k < |passage X ω x - M 0 x|} :=
    by ext; simp [deviation]
  rw [eq]
  exact MeasurableSet.iUnion (fun x => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_passage hm x).sub_const (M 0 x))))

omit [IsProbabilityMeasure μ] in
theorem same_tail (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (iid : ∀ e f, μ.map (X e) = μ.map (X f))
    (M : V → V → ℝ) (ε : ℝ) (k : ℕ) (v : V) :
    μ.real (deviation (shift X v) M ε k) = μ.real (deviation X M ε k) := by
  have inj : Function.Injective (translate v) := by
    intro x y he
    exact Prod.ext (add_right_cancel (congrArg Prod.fst he)) (add_right_cancel (congrArg Prod.snd he))
  have hi' : iIndepFun (shift X v) μ := hi.precomp (g := translate v) inj
  have hm' : ∀ e, Measurable (shift X v e) := fun e => hm (translate v e)
  have eq : μ.map (fun ω e => shift X v e ω) = μ.map (fun ω e => X e ω) := by
    rw [hi'.map_fun_eq_infinitePi_map hm',hi.map_fun_eq_infinitePi_map hm]
    exact congrArg Measure.infinitePi (funext fun e => iid (translate v e) e)
  let A := deviation (fun e (a : Edge → ℝ) => a e) M ε k
  have ma : MeasurableSet A := measurable_deviation (fun e => measurable_pi_apply e) _ _ _
  have pr := congrArg (fun ν : Measure (Edge → ℝ) => ν A) eq
  rw [Measure.map_apply (measurable_pi_iff.mpr hm') ma,
      Measure.map_apply (measurable_pi_iff.mpr hm) ma] at pr
  exact congrArg ENNReal.toReal pr

theorem uniform_tail (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (iid : ∀ e f, μ.map (X e) = μ.map (X f)) (shape : ShapeAtZero μ X M)
    {ε t : ℝ} (ep : 0 < ε) (tp : 0 < t) :
    ∃ k : ℕ, ∀ v, μ.real (deviation (shift X v) M ε k) < t := by
  have anti : Antitone (deviation X M ε) := by
    rintro i j ij ω ⟨x,hx⟩
    exact ⟨x,lt_of_le_of_lt (add_le_add_right (by exact_mod_cast ij) _) hx⟩
  have zero : μ (⋂ k, deviation X M ε k) = 0 := by
    have a := ae_iff.mp (shape ε ep)
    simpa [deviation,Set.ofPred_forall,Set.ofPred_exists] using a
  have h := tendsto_measure_iInter_atTop
    (fun k => (measurable_deviation hm M ε k).nullMeasurableSet) anti ⟨0,measure_ne_top μ _⟩
  rw [zero] at h
  have conv : Tendsto (fun k => μ.real (deviation X M ε k)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,measureReal_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨k,hk⟩ := (conv.eventually_lt_const tp).exists
  exact ⟨k,fun v => (same_tail hi hm iid M ε k v).trans_lt hk⟩

#print axioms uniform_tail
end PolygonTests.Grid
