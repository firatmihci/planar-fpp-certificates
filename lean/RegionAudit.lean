import BallAudit

/-! The random region in ADH (1.1) uses each reached vertex plus [0,1)².
Compare it to an arbitrary compact convex body in the *whole* real plane. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace PolygonTests.Grid

def cellOf (y : Plane) : V := (⌊y.1⌋,⌊y.2⌋)
def scaledPoint (y : Plane) (t : ℝ) : Plane := (y.1 / t,y.2 / t)
def occupied (t : ℝ) (x : Env) : Set Plane := {y | timeTo (cellOf y) x ≤ t}

def regionLimit (ν : ProbabilityMeasure ℝ) (C : Set Plane) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ᵐ x ∂(city ν : Measure Env), ∃ T : ℝ, 0 < T ∧
    ∀ t : ℝ, T ≤ t → ∀ y : Plane,
      (scaledPoint y ((1-a)*t) ∈ C → y ∈ occupied t x) ∧
      (y ∈ occupied t x → scaledPoint y ((1+a)*t) ∈ C)

def realRegionShape (C : Set Plane) : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, admissible ν ∧ regionLimit ν C

variable {C : Set Plane} {ν : ProbabilityMeasure ℝ} {F : Plane → ℝ}

theorem regionLimit.on_lattice (c : regionLimit ν C) : covers ν C := by
  intro a ap ah
  filter_upwards [c a ap ah] with x hx
  obtain ⟨T,p,u⟩ := hx
  refine ⟨T,p,fun t ht z => ?_⟩
  simpa [occupied,cellOf,lattice,scaledPoint,scaledVertex] using u t ht (lattice z)

theorem scaled_point_unit (h : radial F) (y : Plane) {t : ℝ} (tp : 0 < t) :
    scaledPoint y t ∈ unitSet F ↔ F y ≤ t := by
  have eq := h.2 t tp (scaledPoint y t)
  simp only [scaledPoint,mul_div_cancel₀ _ tp.ne',Prod.mk.eta] at eq
  change F (scaledPoint y t) ≤ 1 ↔ _
  rw [eq]
  exact ⟨fun b => (mul_le_mul_of_nonneg_left b tp.le).trans_eq (mul_one _),
    fun b => le_of_mul_le_mul_left (by rwa [mul_one]) tp⟩

theorem SquareNorm.floor_error (q : SquareNorm F) (y : Plane) :
    |F y - F (lattice (cellOf y))| ≤ 2*F (1,0) := by
  have e (s : ℝ) : |s - (⌊s⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one s]
  have upper (u v : Plane) (x : |u.1-v.1| ≤ 1) (y' : |u.2-v.2| ≤ 1) :
      F u - F v ≤ 2*F (1,0) := by
    have b := q.triangle v (u-v)
    rw [add_sub_cancel] at b
    have d := q.triangle (u.1-v.1,0) (0,u.2-v.2)
    have eq : ((u.1-v.1,0):Plane) + (0,u.2-v.2) = u-v := by ext <;> simp
    rw [eq,q.axis (u.1-v.1),q.swap 0 (u.2-v.2),q.axis (u.2-v.2)] at d
    linarith [mul_le_mul_of_nonneg_right x q.positive.le,
      mul_le_mul_of_nonneg_right y' q.positive.le]
  rw [abs_le,neg_le]
  constructor
  · rw [neg_sub]
    apply upper <;> rw [abs_sub_comm] <;> exact e _
  · exact upper _ _ (e _) (e _)

theorem LargeBalls.full (b : LargeBalls ν F) (q : SquareNorm F) :
    regionLimit ν (unitSet F) := by
  intro a ap al
  filter_upwards [b (a/2) (by positivity) (by linarith)] with x hx
  obtain ⟨T,tp,h⟩ := hx
  refine ⟨max T (4*F (1,0)/a),lt_max_of_lt_left tp,fun t ht y => ?_⟩
  have l := le_trans (le_max_left _ _) ht
  have p := tp.trans_le l
  have m := (div_le_iff₀ ap).mp ((le_max_right _ _).trans ht)
  have d := abs_le.mp (q.floor_error y)
  rw [scaled_point_unit q.radialLaw y (mul_pos (sub_pos.mpr al) p),
    scaled_point_unit q.radialLaw y (mul_pos (by positivity) p)]
  constructor
  · intro h1
    apply (h t l (cellOf y)).1
    linarith [d.2,d.1]
  · intro h2
    have := (h t l (cellOf y)).2 h2
    linarith [d.2]

theorem region_iff_test (base : CoxDurrett) (C : Set Plane)
    (compact : IsCompact C) (cv : Convex ℝ C) : realRegionShape C ↔ test C := by
  rw [← growing_iff_test base C compact cv]
  constructor
  · rintro ⟨ν,adm,c⟩
    exact ⟨ν,adm,c.on_lattice⟩
  · rintro ⟨ν,adm,c⟩
    obtain ⟨F,q,b⟩ := base ν adm
    rw [c.unique compact.isClosed cv q b]
    exact ⟨ν,adm,b.full q⟩

#print axioms region_iff_test
#check region_iff_test
#print realRegionShape
#print regionLimit
end PolygonTests.Grid
