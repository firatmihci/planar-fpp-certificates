import Classical
import Mathlib.Analysis.Convex.Topology

/-! External statement audit. Use the two actual growing-set inclusions,
without building a norm or directional limits into the proposed set. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace PolygonTests.Grid

def scaledVertex (z : V) (t : ℝ) : Plane := ((z.1:ℝ)/t,(z.2:ℝ)/t)

def covers (ν : ProbabilityMeasure ℝ) (C : Set Plane) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ᵐ x ∂(city ν : Measure Env), ∃ T : ℝ, 0 < T ∧
    ∀ t : ℝ, T ≤ t → ∀ z : V,
      (scaledVertex z ((1-a)*t) ∈ C → timeTo z x ≤ t) ∧
      (timeTo z x ≤ t → scaledVertex z ((1+a)*t) ∈ C)

def growingShape (C : Set Plane) : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, admissible ν ∧ covers ν C

variable {C D : Set Plane} {ν : ProbabilityMeasure ℝ} {F : Plane → ℝ}

theorem scaled_unit (h : radial F) (z : V) {t : ℝ} (tp : 0 < t) :
    scaledVertex z t ∈ unitSet F ↔ F (lattice z) ≤ t := by
  have eq := h.2 t tp (scaledVertex z t)
  simp only [scaledVertex,mul_div_cancel₀ _ tp.ne'] at eq
  change F (scaledVertex z t) ≤ 1 ↔ _
  rw [lattice,eq]
  exact ⟨fun b => (mul_le_mul_of_nonneg_left b tp.le).trans_eq (mul_one _),
    fun b => le_of_mul_le_mul_left (by rwa [mul_one]) tp⟩

theorem LargeBalls.covers_unit (h : LargeBalls ν F) (q : radial F) :
    covers ν (unitSet F) := by
  intro a ha al
  filter_upwards [h a ha al] with x hx
  obtain ⟨T,p,b⟩ := hx
  refine ⟨T,p,fun t ht z => ?_⟩
  have tp := p.trans_le ht
  rw [scaled_unit q z (mul_pos (sub_pos.mpr al) tp),
    scaled_unit q z (mul_pos (by positivity) tp)]
  exact b t ht z

/-- Compare the two inclusions on a rational point at arbitrarily large
multiples of its denominator. No convergence assumption on C or D is used. -/
theorem covers.point_mem (c : covers ν C) (d : covers ν D) (hd : IsClosed D)
    {z : V} {n : ℕ} (np : 0 < n) (hz : point z n ∈ C) : point z n ∈ D := by
  have pn : (0:ℝ) < n := by exact_mod_cast np
  let f := fun a : ℝ => scaledVertex z ((1+a)*((n:ℝ)/(1-a)))
  have t : ContinuousAt f 0 := by
    unfold f scaledVertex
    fun_prop (disch := norm_num <;> positivity)
  have obs : ∀ᶠ a in 𝓝[>] (0:ℝ), f a ∈ D := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
      with a ha al
    have ap : 0 < a := ha
    have hp : 0 < 1-a := sub_pos.mpr al
    obtain ⟨x,⟨T,pt,u⟩,S,ps,v⟩ := ((c a ap al).and (d a ap al)).exists
    let b := (n:ℝ)/(1-a)
    have bp : 0 < b := div_pos pn hp
    obtain ⟨k,hk⟩ := exists_nat_gt (max T S / b)
    have kp : (0:ℝ) < k := lt_trans (div_pos (lt_max_of_lt_left pt) bp) hk
    have big := (div_lt_iff₀ bp).mp hk
    have i : scaledVertex (k • z) ((1-a)*(k*b)) = point z n := by
      ext <;> simp only [scaledVertex,point,Prod.smul_fst,Prod.smul_snd,b] <;>
        simp only [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast] <;> field_simp
    have j : scaledVertex (k • z) ((1+a)*(k*b)) = f a := by
      ext <;> simp only [scaledVertex,f,Prod.smul_fst,Prod.smul_snd,b] <;>
        simp only [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast] <;> field_simp
    rw [← j]
    exact (v _ ((le_max_right T S).trans big.le) _).2
      ((u _ ((le_max_left T S).trans big.le) _).1 (i.symm ▸ hz))
  have res := hd.mem_of_tendsto (t.continuousWithinAt (s := Set.Ioi 0)) obs
  simpa [f,scaledVertex,point] using res

theorem covers.unique (c : covers ν C) (closed : IsClosed C) (cv : Convex ℝ C)
    (q : SquareNorm F) (b : LargeBalls ν F) : C = unitSet F := by
  have d := b.covers_unit q.radialLaw
  have incl : unitSet F ⊆ C := by
    rw [unit_body q.radialLaw]
    apply closure_minimal _ closed
    rintro _ ⟨z,n,np,hz,rfl⟩
    exact d.point_mem c closed np ((grid_point q.radialLaw _ np).mpr hz)
  have ne : (interior C).Nonempty := by
    have e : F (0,0) = 0 := by rw [q.axis 0]; simp
    exact ⟨(0,0),interior_maximal (show {x | F x < 1} ⊆ C from
      fun x h => incl (show F x ≤ 1 from (show F x < 1 from h).le)) (isOpen_lt q.radialLaw.1 continuous_const)
      (show F (0,0) < 1 by rw [e]; norm_num)⟩
  have cd : IsClosed (unitSet F) := isClosed_le q.radialLaw.1 continuous_const
  refine Subset.antisymm ?_ incl
  have dense : DenseRange (Prod.map (fun p : ℚ => (p:ℝ)) (fun r : ℚ => (r:ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have cl := cv.closure_interior_eq_closure_of_nonempty_interior ne
  rw [closed.closure_eq] at cl
  rw [← cl]
  apply closure_minimal _ cd
  intro x hx
  apply cd.closure_eq ▸ (show x ∈ closure (unitSet F) from ?_)
  rw [mem_closure_iff]
  intro U op mem
  obtain ⟨⟨p,r⟩,u,i⟩ := dense.exists_mem_open (op.inter isOpen_interior) ⟨x,mem,hx⟩
  obtain ⟨z,n,np,eq⟩ := point_of_rat p r
  have h : ((p:ℝ),(r:ℝ)) ∈ C := interior_subset i
  rw [eq] at h
  refine ⟨((p:ℝ),(r:ℝ)),u,?_⟩
  rw [eq]
  exact c.point_mem d cd np h

theorem growing_iff_test (base : CoxDurrett) (C : Set Plane)
    (compact : IsCompact C) (cv : Convex ℝ C) : growingShape C ↔ test C := by
  rw [← planar_classification base]
  constructor
  · rintro ⟨ν,adm,c⟩
    obtain ⟨F,q,b⟩ := base ν adm
    refine ⟨ν,adm,F,q.radialLaw,c.unique compact.isClosed cv q b,fun z => ?_⟩
    simpa only [onGrid,sub_zero,timeTo] using shape_ray (b.origin adm.1 q) q.gauge z
  · rintro ⟨ν,adm,G,rg,h,ray⟩
    obtain ⟨F,q,b⟩ := base ν adm
    rw [h,identify rg q.radialLaw ray q.gauge (b.origin adm.1 q)]
    exact ⟨ν,adm,b.covers_unit q.radialLaw⟩

#print axioms growing_iff_test
#check growing_iff_test
end PolygonTests.Grid
