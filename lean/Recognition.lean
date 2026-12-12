import Directions

/-! A direct characterization by finite certificates. Unlike the polygon
construction, it has no geometric enumeration or strict-witness inputs. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace PolygonTests.Grid

def Certifies (k r : ℕ) (G : V → V → ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ η ∈ grids k n, Clear η G r ∧
    ∀ z ∈ moves r 0, Short η z (G 0 z + 1/(r:ℝ))

def passAll (G : V → V → ℝ) : Prop :=
  ∃ k, ∀ r, 10 ≤ r → Certifies k r G

variable {k : ℕ} (I : Limits k) {G : V → V → ℝ} {d : ℝ}

theorem Limits.direct (g : Gauge G d) (inv : Invariant G) (ν : Laws k) (e : I.M ν 0 = G 0)
    {r : ℕ} (hr : 10 ≤ r) : Certifies k r G := by
  have lower := I.clear g inv ν (fun _ => by rw [e]) hr
  have approx := grids_dense k ν
  have low : ∀ᶠ n in atTop, Clear (approximate k n ν) G r :=
    approx.eventually ((clear_open k G r).mem_nhds lower)
  have high : ∀ᶠ n in atTop, ∀ z ∈ moves r 0, Short (approximate k n ν) z (G 0 z + 1/(r:ℝ)) := by
    apply (moves r 0).eventually_all.mpr
    intro z _
    have h : I.M ν 0 z < G 0 z + 1/(r:ℝ) := by
      rw [e]
      have : 0 < r := by omega
      exact lt_add_of_pos_right _ (by positivity)
    exact approx.eventually ((short_open _ _ _).mem_nhds
      ((short_iff ν (I.shape ν) (I.norm ν) z _).mpr h))
  obtain ⟨n,hn,lo,hi⟩ := ((eventually_ge_atTop 1).and (low.and high)).exists
  exact ⟨n,hn,_,(grids_cover k n hn ν).1,lo,hi⟩

theorem expanding (z : V) : ∀ᶠ r in atTop, z ∈ moves r 0 := by
  filter_upwards [eventually_ge_atTop (δ 0 z)] with r hr
  simp only [moves,δ,mem_product,mem_Icc,Prod.fst_zero,Prod.snd_zero] at *
  omega

theorem Limits.reverse (g : Gauge G d) (inv : Invariant G)
    (all : ∀ r, 10 ≤ r → Certifies k r G) : ∃ ν : Laws k, I.M ν 0 = G 0 := by
  have witness (i : ℕ) : ∃ η : Laws k, Clear η G (i+10) ∧
      ∀ z ∈ moves (i+10) 0, Short η z (G 0 z + 1/((i+10 : ℕ):ℝ)) := by
    obtain ⟨_,_,η,_,h⟩ := all (i+10) (by omega)
    exact ⟨η,h⟩
  choose η hη using witness
  let _ : CompactSpace (Laws k) := lawsCompact k
  obtain ⟨ν,_,φ,incr,conv⟩ := isCompact_univ.tendsto_subseq (fun i => Set.mem_univ (η i))
  have growth : Tendsto (fun i => φ i + 10) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (φ i) 10) incr.tendsto_atTop
  refine ⟨ν,funext fun z => ?_⟩
  have lim : Tendsto (fun i => I.M (η (φ i)) 0 z) atTop (𝓝 (I.M ν 0 z)) :=
    ((I.continuous z).tendsto ν).comp conv
  have small : Tendsto (fun i => 1/((φ i+10 : ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp growth)
  have high : I.M ν 0 z ≤ G 0 z + 0 := by
    apply le_of_tendsto_of_tendsto lim (small.const_add (G 0 z))
    filter_upwards [growth.eventually (expanding z)] with i hi
    exact ((short_iff _ (I.shape _) (I.norm _) _ _).mp ((hη (φ i)).2 z hi)).le
  have low : 1 * G 0 z ≤ I.M ν 0 z := by
    apply le_of_tendsto_of_tendsto ((Catalogue.shrink_limit.comp growth).mul_const (G 0 z)) lim
    exact Eventually.of_forall fun i => I.lower g inv (by omega) (hη (φ i)).1 z
  rw [one_mul] at low
  rw [add_zero] at high
  exact le_antisymm high low

/-- The only model input is the classical shape theorem, including the
standard properties of its limiting norm. The declared test uses only G,
a single natural class index and finite data separately at each precision. -/
theorem recognition (classicalShape : ClassicalShape) (g : Gauge G d) (inv : Invariant G) :
    realized (G 0) ↔ passAll G := by
  constructor
  · rintro ⟨ν,hν,M,c,gm,shape,eq⟩
    obtain ⟨k,hk⟩ := (exhaustion ν).mp hν
    let I := classicalShape.limits k
    let μ : Laws k := ⟨ν,hk⟩
    have agree : I.M μ 0 = M 0 := by
      funext z
      obtain ⟨x,h₁,h₂⟩ := ((shape_ray (I.shape μ) (I.norm μ) z).and
        (shape_ray shape gm z)).exists
      exact tendsto_nhds_unique h₁ h₂
    exact ⟨k,fun _ hr => I.direct g inv μ (agree.trans eq) hr⟩
  · rintro ⟨k,h⟩
    let I := classicalShape.limits k
    obtain ⟨ν,eq⟩ := I.reverse g inv h
    exact ⟨ν.val,(exhaustion ν.val).mpr ⟨k,ν.property⟩,I.M ν,I.c ν,I.norm ν,I.shape ν,eq⟩

#print axioms recognition
end PolygonTests.Grid
