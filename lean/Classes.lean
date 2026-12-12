import Coupling
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Concrete law classes and exhaustion for the square lattice. -/
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical
noncomputable section
namespace PolygonTests.Grid

def fourDraws (ν : ProbabilityMeasure ℝ) :=
  Measure.infinitePi (fun _ : Fin 4 => (ν : Measure ℝ))

def admissible (ν : ProbabilityMeasure ℝ) : Prop :=
  (∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t) ∧ (ν : Measure ℝ).real {0} < 1/2 ∧
    Integrable (fun t => fourMin t ^ 2) (fourDraws ν)

def classSet (K : ℝ) : Set (ProbabilityMeasure ℝ) :=
  {ν | (∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t) ∧
    (ν : Measure ℝ).real (Set.Iio (1/K)) ≤ 1/2 - 1/K ∧ Second (fourDraws ν) fourMin K}

abbrev Laws (k : ℕ) := ↥(classSet ((k : ℝ) + 3))

theorem exhaustion (ν : ProbabilityMeasure ℝ) :
    admissible ν ↔ ∃ k : ℕ, ν ∈ classSet ((k : ℝ)+3) := by
  constructor
  · rintro ⟨nn,subcrit,fin⟩
    have big : Tendsto (fun k : ℕ => (k : ℝ)+3) atTop atTop :=
      tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3))
        tendsto_natCast_atTop_atTop
    have small : Tendsto (fun k : ℕ => 1 / ((k : ℝ)+3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop big
    let A (k : ℕ) := Set.Iio (1/((k : ℝ)+3))
    have anti : Antitone A := by
      intro i j h
      exact Set.Iio_subset_Iio (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (by exact_mod_cast h) _))
    have eq : (⋂ k, A k) =ᵐ[(ν : Measure ℝ)] ({0} : Set ℝ) := by
      filter_upwards [nn] with t ht
      simp only [Set.mem_iInter, A, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra ne
        obtain ⟨k, hk⟩ := (small.eventually_lt_const (lt_of_le_of_ne ht (Ne.symm ne))).exists
        exact (not_lt_of_ge hk.le) (h k)
      · rintro rfl k
        positivity
    have h := tendsto_measure_iInter_atTop (μ := (ν : Measure ℝ))
      (fun k : ℕ => (show MeasurableSet (A k) from measurableSet_Iio).nullMeasurableSet)
      anti ⟨0,measure_ne_top _ _⟩
    rw [measure_congr eq] at h
    have lim : Tendsto (fun k => (ν : Measure ℝ).real (A k)) atTop
        (𝓝 ((ν : Measure ℝ).real {0})) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    have cutoff : Tendsto (fun k : ℕ => (1:ℝ)/2 - 1/((k : ℝ)+3)) atTop (𝓝 (1/2)) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).sub small
    obtain ⟨k,hk,mk⟩ := ((lim.eventually_lt cutoff subcrit).and
      (big.eventually (eventually_ge_atTop (∫ t, fourMin t ^ 2 ∂fourDraws ν)))).exists
    exact ⟨k,nn,hk.le,fin,mk⟩
  · rintro ⟨k,nn,bd,fin,_⟩
    have sub : ({0} : Set ℝ) ⊆ Set.Iio (1/((k : ℝ)+3)) :=
      Set.singleton_subset_iff.mpr (show (0:ℝ) < 1/((k : ℝ)+3) by positivity)
    exact ⟨nn,lt_of_le_of_lt ((measureReal_mono sub).trans bd) (sub_lt_self _ (by positivity)),fin⟩

def metropolis (k : ℕ) (ν : Laws k) := city ν.val

set_option maxHeartbeats 1600000
/-- Remaining hypotheses. The table and plan data are abstract here. -/
structure ClassData (W : Type) (k : ℕ) where
  weak : Continuous (metropolis k)
  M : Laws k → V → V → ℝ
  c : Laws k → ℝ
  gauge : ∀ ν, Gauge (M ν) (c ν)
  inv : ∀ ν x y v, M ν (x-v) (y-v) = M ν x y
  shape : ∀ ν, ShapeAtZero (city ν.val) weights (M ν)
  tables : ℕ → Finset (Laws k)
  round : ℕ → Laws k → Laws k
  member : ∀ n, 1 ≤ n → ∀ ν, round n ν ∈ tables n
  coupling : ∀ n, 1 ≤ n → ∀ ν, PairClose (round n ν).val ν.val n ((k:ℝ)+3)
  plan : W → Plan
  data : ℕ → Finset (W × ℕ)
  exhaust : ∀ w, ∀ᶠ n in atTop, w ∈ data n
  interior : ∀ r, 10 ≤ r → ∀ ν, ∃ w, (∀ v ∈ (plan w).verts, v.mean (city ν.val) < v.m) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, scaleDown r (plan w).H x y + 4 * ε * δ x y ≤ M ν x y

def ClassData.toModel {k : ℕ} {W : Type} (J : ClassData W k) :
    Model (Laws k) W ((k : ℝ)+3) where
  env := metropolis k
  weak := J.weak
  hK := by linarith [Nat.cast_nonneg (α := ℝ) k]
  indep ν := city_indep ν.val
  same ν e f := (city_marginal ν.val e).trans (city_marginal ν.val f).symm
  nn ν := city_nn ν.property.1
  moment ν := by
    unfold metropolis FourMoment
    simp_rw [city_marginal]
    exact ν.property.2.2
  M := J.M
  c := J.c
  gauge := J.gauge
  inv := J.inv
  shape := J.shape
  tables := J.tables
  round := J.round
  member := J.member
  coupling n hn ν := (J.coupling n hn ν).lift
  plan := J.plan
  data := J.data
  exhaust := J.exhaust
  interior := J.interior

def realized (C : V → ℝ) : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, admissible ν ∧
    ∃ M c, Gauge M c ∧ ShapeAtZero (city ν) weights M ∧ M 0 = C

theorem class_characterization {W : Type} (compact : ∀ k, CompactSpace (Laws k))
    (J : ∀ k, ClassData W k) (C : V → ℝ) :
    realized C ↔ ∃ k, ∀ r (hr : 10 ≤ r), ∃ H ∈ (J k).toModel.toInputs.scheme.catalogue r hr,
      Catalogue.Fits r C H := by
  let _ : ∀ k, CompactSpace (Laws k) := compact
  rw [← refined_classification (fun k => (J k).toModel) C]
  constructor
  · rintro ⟨ν,hν,M,c,g,shape,rfl⟩
    obtain ⟨k,hk⟩ := (exhaustion ν).mp hν
    let η : Laws k := ⟨ν,hk⟩
    refine ⟨k,η,?_⟩
    funext z
    have a := shape_ray ((J k).shape η) ((J k).gauge η) z
    have b := shape_ray shape g z
    obtain ⟨ω,h₁,h₂⟩ := (a.and b).exists
    exact tendsto_nhds_unique h₁ h₂
  · rintro ⟨k,ν,eq⟩
    exact ⟨ν.val,(exhaustion ν.val).mpr ⟨k,ν.property⟩,(J k).M ν,(J k).c ν,
      (J k).gauge ν,(J k).shape ν,eq⟩

#print axioms exhaustion
#print axioms class_characterization
end PolygonTests.Grid
