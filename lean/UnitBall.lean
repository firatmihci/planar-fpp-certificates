import Plane

/-! The planar statement with the usual unit sublevel set and actual ray
limits. The single input FPPShape is a form of the classical shape theorem. -/
open MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

def lattice (z : V) : Plane := ((z.1:ℝ),(z.2:ℝ))
def onGrid (F : Plane → ℝ) (x y : V) := F (lattice (y-x))
def unitSet (F : Plane → ℝ) : Set Plane := {x | F x ≤ 1}

def radial (F : Plane → ℝ) : Prop :=
  Continuous F ∧ ∀ (a : ℝ), 0 < a → ∀ x : Plane, F (a*x.1,a*x.2) = a * F x

theorem point_of_rat (p q : ℚ) : ∃ z : V, ∃ n : ℕ, 0 < n ∧ ((p:ℝ),(q:ℝ)) = point z n := by
  have hp := p.den_pos
  have hq := q.den_pos
  refine ⟨(p.num*q.den,q.num*p.den),p.den*q.den,by positivity,?_⟩
  rw [point,Rat.cast_def,Rat.cast_def]
  push_cast
  ext <;> simp only <;> field_simp

theorem grid_point {F : Plane → ℝ} (h : radial F) (z : V) {n : ℕ} (np : 0 < n) :
    point z n ∈ unitSet F ↔ onGrid F 0 z ≤ n := by
  have pos : (0:ℝ) < n := by exact_mod_cast np
  have eq := h.2 n pos (point z n)
  simp only [point,mul_div_cancel₀ _ pos.ne'] at eq
  change F (point z n) ≤ 1 ↔ _
  simp only [onGrid,sub_zero,lattice,point,eq]
  exact ⟨fun b => (mul_le_mul_of_nonneg_left b pos.le).trans_eq (mul_one _),
    fun b => le_of_mul_le_mul_left (by rwa [mul_one]) pos⟩

theorem unit_body {F : Plane → ℝ} (h : radial F) : unitSet F = body (onGrid F 0) := by
  apply Subset.antisymm
  · intro x hx
    have fx : F x ≤ 1 := hx
    rw [body,mem_closure_iff]
    intro U op mem
    let move := fun a : ℝ => (a*x.1,a*x.2)
    have cont : Continuous move := by unfold move; fun_prop
    have nh : ∀ᶠ a in 𝓝[<] (1:ℝ), move a ∈ U :=
      ((cont.continuousAt (x := 1)).continuousWithinAt).eventually
        (op.mem_nhds (by simpa [move] using mem))
    obtain ⟨a,ua,pos,lt⟩ := (nh.and ((eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).and self_mem_nhdsWithin)).exists
    have strict : F (move a) < 1 := by
      unfold move
      rw [h.2 a pos]
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left fx pos.le).trans_eq (mul_one _)) lt
    have dense : DenseRange (Prod.map (fun p : ℚ => (p:ℝ)) (fun q : ℚ => (q:ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    obtain ⟨⟨p,q⟩,inU,fast⟩ := dense.exists_mem_open
      (op.inter (isOpen_lt h.1 (continuous_const (y := (1:ℝ))))) ⟨move a,ua,strict⟩
    obtain ⟨z,n,np,eq⟩ := point_of_rat p q
    have ok : ((p:ℝ),(q:ℝ)) ∈ unitSet F := (show F ((p:ℝ),(q:ℝ)) < 1 from fast).le
    rw [eq] at ok
    exact ⟨_,inU,z,n,np,(grid_point h _ np).mp ok,eq⟩
  · apply closure_minimal _ (isClosed_le h.1 continuous_const)
    rintro _ ⟨z,n,np,b,rfl⟩
    exact (grid_point h z np).mpr b

def FPPShape : Prop :=
  ∀ ν : ProbabilityMeasure ℝ, admissible ν →
    ∃ F, radial F ∧ Gauge (onGrid F) (F (1,0)) ∧ ShapeAtZero (city ν) weights (onGrid F)

def limitShape (C : Set Plane) : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, admissible ν ∧ ∃ F, radial F ∧ C = unitSet F ∧
    ∀ z : V, ∀ᵐ x ∂(city ν : Measure Env),
      Tendsto (fun n : ℕ => timeTo (n • z) x / n) atTop (𝓝 (F (lattice z)))

def test (C : Set Plane) : Prop :=
  C = body (profile C) ∧ Gauge (fromOrigin (profile C)) (profile C (1,0)) ∧
    passAll (fromOrigin (profile C))

theorem grid_inv (F : Plane → ℝ) : Invariant (onGrid F) := by
  intro x y v
  simp [onGrid]

theorem FPPShape.classicalShape (base : FPPShape) : ClassicalShape := by
  intro ν h
  obtain ⟨F,_,g,s⟩ := base ν h
  exact ⟨_,_,g,grid_inv F,s⟩

theorem identify {ν : ProbabilityMeasure ℝ} {F M : Plane → ℝ}
    (rf : radial F) (rm : radial M)
    (f : ∀ z : V, ∀ᵐ x ∂(city ν : Measure Env),
      Tendsto (fun n : ℕ => timeTo (n • z) x / n) atTop (𝓝 (F (lattice z))))
    (g : Gauge (onGrid M) (M (1,0))) (s : ShapeAtZero (city ν) weights (onGrid M)) :
    unitSet F = unitSet M := by
  rw [unit_body rf,unit_body rm]
  apply congrArg body
  funext z
  obtain ⟨_,a,b⟩ := ((f z).and (shape_ray s g z)).exists
  have eq := tendsto_nhds_unique a b
  simpa only [onGrid,sub_zero] using eq

/-- A planar characterization whose test has no unknown real distribution
or limiting norm. The only input is the classical FPP shape theorem. -/
theorem classification (base : FPPShape) (C : Set Plane) :
    limitShape C ↔ test C := by
  constructor
  · rintro ⟨ν,hν,F,rf,rfl,ray⟩
    obtain ⟨M,rm,g,s⟩ := base ν hν
    have radialEq : fromOrigin (onGrid M 0) = onGrid M := by
      funext x y
      simp [fromOrigin,onGrid]
    have axis : onGrid M 0 (1,0) = M (1,0) := by simp [onGrid,lattice]
    unfold test
    rw [identify rf rm ray g s,unit_body rm,recover g,radialEq,axis]
    exact ⟨rfl,g,(recognition base.classicalShape g (grid_inv M)).mp ⟨ν,hν,_,_,g,s,rfl⟩⟩
  · rintro ⟨e,g,h⟩
    obtain ⟨ν,hν,M,c,gm,_,sm,eq⟩ := (plane_test base.classicalShape C).mpr
      ⟨e,⟨_,g⟩,h⟩
    obtain ⟨F,rf,gf,sf⟩ := base ν hν
    have same : M 0 = onGrid F 0 := by
      funext z
      obtain ⟨_,a,b⟩ := ((shape_ray sm gm z).and (shape_ray sf gf z)).exists
      exact tendsto_nhds_unique a b
    refine ⟨ν,hν,F,rf,by rw [eq,same,unit_body rf],?_⟩
    intro z
    simpa only [onGrid,sub_zero,timeTo] using shape_ray sf gf z

#print axioms unit_body
#print axioms classification
end PolygonTests.Grid
