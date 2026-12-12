import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The abstract compactness part of sections 7–13 at fixed K. Law is the class
D_K with its relative topology. A witness packages a polygon, a block scale
and all vertex/box data. Directions may be lattice vectors. All assumptions
specific to percolation or to the rational rounding construction are listed
in Scheme. The class itself is not assumed to have a continuous shape map.
-/
open Filter Topology Finset
open scoped Classical
noncomputable section

namespace PolygonTests.Catalogue

def shrink (r : ℕ) : ℝ := 1 - 5/(r : ℝ)

theorem shrink_pos {r : ℕ} (hr : 10 ≤ r) : 0 < shrink r := by
  have h : (5 : ℝ) < ↑r := by exact_mod_cast (show 5 < r by omega)
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < r)).mpr h)

theorem shrink_limit : Tendsto shrink atTop (𝓝 1) := by
  have hz : Tendsto (fun r : ℕ => (5 : ℝ) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold shrink
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz

variable {Law Witness Dir : Type} [TopologicalSpace Law]

/-- A gauge test expressed directly in directions. H is the gauge of the
inner polygon. A is the gauge of the candidate body. -/
def Fits (r : ℕ) (A H : Dir → ℝ) : Prop :=
  ∀ z, A z ≤ H z ∧ shrink r * H z ≤ A z

theorem compare {r : ℕ} {A B H : Dir → ℝ} (hr : 10 ≤ r)
    (a : Fits r A H) (b : Fits r B H) (z : Dir) : shrink r * A z ≤ B z :=
  (mul_le_mul_of_nonneg_left (a z).1 (shrink_pos hr).le).trans (b z).2

/-- Cost is the largest excess of a finite vertex expectation over its
threshold. Fee is a common nonnegative error bound for that witness.
Using one maximum fee for all vertices is sufficient for termination.
The Boolean stage test may instead use separate fees at the vertices. -/
structure Scheme (Law Witness Dir : Type) [TopologicalSpace Law] where
  shape : Law → Dir → ℝ
  poly : Witness → Dir → ℝ
  poly_nn : ∀ w z, 0 ≤ poly w z
  grid : ℕ → Finset Law
  round : ℕ → Law → Law
  covered : ∀ n, 1 ≤ n → ∀ ν, round n ν ∈ grid n
  mono : ∀ n, 1 ≤ n → ∀ ν z, shape (round n ν) z ≤ shape ν z
  data : ℕ → Finset Witness
  exhaust : ∀ w, ∀ᶠ n in atTop, w ∈ data n
  low : ℕ → Witness → Law → Prop
  low_open : ∀ r w, IsOpen {ν | low r w ν}
  cost : Witness → Law → ℝ
  cost_open : ∀ w t, IsOpen {ν | cost w ν < t}
  fee : Witness → ℕ → ℝ
  vanishes : ∀ w, Tendsto (fee w) atTop (𝓝 0)
  upperTest : ℕ → Witness → Law → Prop
  enough : ∀ n, 1 ≤ n → ∀ w η, cost w η + fee w n < 0 → upperTest n w η
  safe : ∀ n, 1 ≤ n → ∀ w η, upperTest n w η → cost w η < 0
  transfer : ∀ n, 1 ≤ n → ∀ w ν, upperTest n w (round n ν) → cost w ν < 0
  strict : ∀ r, 10 ≤ r → ∀ ν, ∃ w, low r w ν ∧ cost w ν < 0
  lower : ∀ r, 10 ≤ r → ∀ w ν, low r w ν → ∀ z,
    (1 - 4/(r : ℝ)) * ((1 - 1/(r : ℝ)) * poly w z) ≤ shape ν z
  upper : ∀ w ν, cost w ν < 0 → ∀ z, shape ν z ≤ poly w z

namespace Scheme
variable (S : Scheme Law Witness Dir)

def valid (r n : ℕ) (w : Witness) (η : Law) : Prop :=
  w ∈ S.data n ∧ S.low r w η ∧ S.upperTest n w η

def done (r n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ η ∈ S.grid n, ∃ w, S.valid r n w η

def listing (r n : ℕ) : Finset (Dir → ℝ) :=
  (S.grid n).biUnion fun η =>
    ((S.data n).filter (fun w => S.low r w η ∧ S.upperTest n w η)).image S.poly

theorem mem_listing {r n : ℕ} {H : Dir → ℝ} :
    H ∈ S.listing r n ↔ ∃ η ∈ S.grid n, ∃ w, S.valid r n w η ∧ S.poly w = H := by
  simp only [listing,mem_biUnion,mem_image,mem_filter,valid]

theorem improved {r : ℕ} (hr : 10 ≤ r) {w : Witness} {ν : Law}
    (lo : S.low r w ν) (z : Dir) : shrink r * S.poly w z ≤ S.shape ν z := by
  have rp : (0 : ℝ) < ↑r := by exact_mod_cast (show 0 < r by omega)
  apply le_trans _ (S.lower r hr w ν lo z)
  unfold shrink
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (S.poly_nn w z)
  field_simp
  linarith

theorem original {r : ℕ} (hr : 10 ≤ r) {w : Witness} {ν : Law}
    (lo : S.low r w ν) (hi : S.cost w ν < 0) :
    Fits r (S.shape ν) (S.poly w) :=
  fun z => ⟨S.upper w ν hi z, S.improved hr lo z⟩

theorem stability {r : ℕ} (hr : 10 ≤ r) (ν : Law) :
    ∃ w, ∃ U ∈ 𝓝 ν, ∃ N, ∀ n ≥ N, ∀ η ∈ U, S.valid r n w η := by
  obtain ⟨w,lo,hi⟩ := S.strict r hr ν
  let U := {η | S.low r w η} ∩ {η | S.cost w η < S.cost w ν / 2}
  have nb : U ∈ 𝓝 ν := ((S.low_open r w).inter (S.cost_open w _)).mem_nhds
    ⟨lo, by change S.cost w ν < S.cost w ν / 2; linarith⟩
  have tiny := (S.vanishes w).eventually_lt_const (show 0 < -(S.cost w ν / 2) by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((S.exhaust w).and (tiny.and (eventually_ge_atTop 1)))
  refine ⟨w,U,nb,N,fun n hn η hη => ?_⟩
  obtain ⟨data,fee,pos⟩ := hN n hn
  have c : S.cost w η < S.cost w ν / 2 := hη.2
  exact ⟨data,hη.1,S.enough n pos w η (by linarith)⟩

variable [CompactSpace Law]

/-- Finitely many stable certificates suffice. All sufficiently large stages
succeed, even though the grids are allowed to change completely. -/
theorem termination {r : ℕ} (hr : 10 ≤ r) : ∀ᶠ n in atTop, S.done r n := by
  choose w U nb N ok using S.stability hr
  obtain ⟨t,_,cover⟩ := isCompact_univ.elim_nhds_subcover U (fun ν _ => nb ν)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (t.sup N)] with n pos hn
  refine ⟨pos,fun η _ => ?_⟩
  obtain ⟨ν,hν,inU⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ η))
  exact ⟨w ν,ok ν n ((Finset.le_sup hν).trans hn) η inU⟩

def first (r : ℕ) (hr : 10 ≤ r) : ℕ := Nat.find (S.termination hr).exists

theorem first_ok (r : ℕ) (hr : 10 ≤ r) : S.done r (S.first r hr) :=
  Nat.find_spec (S.termination hr).exists

theorem first_le {r n : ℕ} (hr : 10 ≤ r) (hn : S.done r n) : S.first r hr ≤ n :=
  Nat.find_min' (S.termination hr).exists hn

def catalogue (r : ℕ) (hr : 10 ≤ r) := S.listing r (S.first r hr)

theorem covers (ν : Law) (r : ℕ) (hr : 10 ≤ r) :
    ∃ H ∈ S.catalogue r hr, Fits r (S.shape ν) H := by
  let n := S.first r hr
  obtain ⟨pos,all⟩ := S.first_ok r hr
  have inside := S.covered n pos ν
  obtain ⟨w,v⟩ := all (S.round n ν) inside
  refine ⟨S.poly w,S.mem_listing.mpr ⟨_,inside,w,v,rfl⟩,fun z => ?_⟩
  exact ⟨S.upper w ν (S.transfer n pos w ν v.2.2) z,
    (S.improved hr v.2.1 z).trans (S.mono n pos ν z)⟩

theorem realized {r : ℕ} (hr : 10 ≤ r) {H : Dir → ℝ} (mem : H ∈ S.catalogue r hr) :
    ∃ η : Law, Fits r (S.shape η) H := by
  obtain ⟨η,_,w,v,rfl⟩ := S.mem_listing.mp mem
  exact ⟨η,S.original hr v.2.1 (S.safe _ (S.first_ok r hr).1 w η v.2.2)⟩

omit [CompactSpace Law] in
theorem common {r : ℕ} (hr : 10 ≤ r) (ν : Law) (z : Dir) :
    ∀ᶠ η in 𝓝 ν, shrink r * S.shape ν z ≤ S.shape η z ∧
      shrink r * S.shape η z ≤ S.shape ν z := by
  obtain ⟨w,lo,hi⟩ := S.strict r hr ν
  have here := S.original hr lo hi
  have n1 : ∀ᶠ η in 𝓝 ν, S.low r w η := (S.low_open r w).mem_nhds lo
  have n2 : ∀ᶠ η in 𝓝 ν, S.cost w η < 0 := (S.cost_open w 0).mem_nhds hi
  filter_upwards [n1,n2] with η h1 h2
  have there := S.original hr h1 h2
  exact ⟨compare hr here there z, compare hr there here z⟩

omit [CompactSpace Law] in
theorem directional (z : Dir) : Continuous (fun ν => S.shape ν z) := by
  refine continuous_iff_continuousAt.mpr fun ν => tendsto_order.mpr ⟨?_,?_⟩
  · intro t ht
    have h : t < 1 * S.shape ν z := by simpa using ht
    obtain ⟨r,hr,hlt⟩ := ((eventually_ge_atTop 10).and
      ((shrink_limit.mul_const (S.shape ν z)).eventually_const_lt h)).exists
    filter_upwards [S.common hr ν z] with η hη
    exact hlt.trans_le hη.1
  · intro t ht
    have h : S.shape ν z < 1 * t := by simpa using ht
    obtain ⟨r,hr,hlt⟩ := ((eventually_ge_atTop 10).and
      ((shrink_limit.mul_const t).eventually_const_lt h)).exists
    filter_upwards [S.common hr ν z] with η hη
    exact lt_of_mul_lt_mul_left (hη.2.trans_lt hlt) (shrink_pos hr).le

/-- One fixed class. The witnesses and grids may change with resolution.
The same limiting law must work in every direction simultaneously. -/
theorem characterization [FirstCountableTopology Law] (C : Dir → ℝ) :
    (∃ ν : Law, S.shape ν = C) ↔
      ∀ r (hr : 10 ≤ r), ∃ H ∈ S.catalogue r hr, Fits r C H := by
  constructor
  · rintro ⟨ν,rfl⟩
    exact S.covers ν
  · intro pass
    have approx (n : ℕ) : ∃ η : Law, ∀ z,
        shrink (n+10) * C z ≤ S.shape η z ∧ shrink (n+10) * S.shape η z ≤ C z := by
      have hr : 10 ≤ n+10 := by omega
      obtain ⟨H,mem,fits⟩ := pass (n+10) hr
      obtain ⟨η,fitη⟩ := S.realized hr mem
      exact ⟨η,fun z => ⟨compare hr fits fitη z,compare hr fitη fits z⟩⟩
    choose η hη using approx
    obtain ⟨ν,_,φ,incr,conv⟩ :=
      isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (η n))
    refine ⟨ν,funext fun z => ?_⟩
    have tend : Tendsto (fun n => S.shape (η (φ n)) z) atTop (𝓝 (S.shape ν z)) :=
      ((S.directional z).tendsto ν).comp conv
    have high : Tendsto (fun n => φ n + 10) atTop atTop := by
      apply tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) 10)
      exact incr.tendsto_atTop
    have scale : Tendsto (fun n => shrink (φ n + 10)) atTop (𝓝 1) :=
      shrink_limit.comp high
    have left : 1 * C z ≤ S.shape ν z :=
      le_of_tendsto_of_tendsto (scale.mul_const (C z)) tend
        (Eventually.of_forall fun n => (hη (φ n) z).1)
    have right : 1 * S.shape ν z ≤ C z :=
      le_of_tendsto (scale.mul tend) (Eventually.of_forall fun n => (hη (φ n) z).2)
    rw [one_mul] at left right
    exact le_antisymm right left

end Scheme

/-- In a sequence of compact classes, the class index stays outside the
universal quantifier over resolutions. This is the outer quantifier of §13. -/
theorem fixed_class {L : ℕ → Type} [∀ k, TopologicalSpace (L k)]
    [∀ k, CompactSpace (L k)] [∀ k, FirstCountableTopology (L k)]
    (S : ∀ k, Scheme (L k) Witness Dir) (C : Dir → ℝ) :
    (∃ k, 3 ≤ k ∧ ∃ ν, (S k).shape ν = C) ↔
    ∃ k, 3 ≤ k ∧ ∀ r (hr : 10 ≤ r), ∃ H ∈ (S k).catalogue r hr, Fits r C H := by
  exact exists_congr fun k => and_congr_right fun _ => (S k).characterization C

#print axioms Scheme.termination
#print axioms Scheme.directional
#print axioms Scheme.characterization
#print axioms fixed_class
end PolygonTests.Catalogue
