import Passage

/-! Four actual edge-disjoint routes for each nearest-neighbour step. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace PolygonTests.Grid

def sides {n : ℕ} (q : Fin (n+1) → V) (j : Fin n) : Edge := edge (q j.castSucc) (q j.succ)
def follows (z : V) {n : ℕ} (q : Fin (n+1) → V) : Prop :=
  q 0 = 0 ∧ q (Fin.last n) = z ∧ ∀ j : Fin n, adjacent (q j.castSucc) (q j.succ)

instance (a b : V) : Decidable (adjacent a b) := by unfold adjacent; infer_instance
instance (z : V) {n : ℕ} (q : Fin (n+1) → V) : Decidable (follows z q) := by
  unfold follows; infer_instance

structure Fan (z : V) where
  adj : adjacent 0 z
  a : Fin 4 → V
  b : Fin 4 → V
  c : Fin 10 → V
  ha : follows z a
  hb : follows z b
  hc : follows z c
  sep : ∀ (i j : Fin 3) (k : Fin 9) (s t : Fin 4),
    ![edge 0 z, sides a i, sides b j, sides c k] s =
      ![edge 0 z, sides a i, sides b j, sides c k] t → s = t

set_option maxHeartbeats 3000000

def east : Fan (1,0) where
  adj := by decide
  a := ![(0,0),(0,1),(1,1),(1,0)]
  b := ![(0,0),(0,-1),(1,-1),(1,0)]
  c := ![(0,0),(-1,0),(-1,1),(-1,2),(0,2),(1,2),(2,2),(2,1),(2,0),(1,0)]
  ha := by decide
  hb := by decide
  hc := by decide
  sep := by decide +kernel

def north : Fan (0,1) where
  adj := by decide
  a := ![(0,0),(-1,0),(-1,1),(0,1)]
  b := ![(0,0),(1,0),(1,1),(0,1)]
  c := ![(0,0),(0,-1),(-1,-1),(-2,-1),(-2,0),(-2,1),(-2,2),(-1,2),(0,2),(0,1)]
  ha := by decide
  hb := by decide
  hc := by decide
  sep := by decide +kernel

def west : Fan (-1,0) where
  adj := by decide
  a := ![(0,0),(0,-1),(-1,-1),(-1,0)]
  b := ![(0,0),(0,1),(-1,1),(-1,0)]
  c := ![(0,0),(1,0),(1,-1),(1,-2),(0,-2),(-1,-2),(-2,-2),(-2,-1),(-2,0),(-1,0)]
  ha := by decide
  hb := by decide
  hc := by decide
  sep := by decide +kernel

def south : Fan (0,-1) where
  adj := by decide
  a := ![(0,0),(1,0),(1,-1),(0,-1)]
  b := ![(0,0),(-1,0),(-1,-1),(0,-1)]
  c := ![(0,0),(0,1),(1,1),(2,1),(2,0),(2,-1),(2,-2),(1,-2),(0,-2),(0,-1)]
  ha := by decide
  hb := by decide
  hc := by decide
  sep := by decide +kernel

theorem has_fan {z : V} (h : adjacent 0 z) : Nonempty (Fan z) := by
  rcases z with ⟨a,b⟩
  simp only [adjacent,Prod.fst_zero,Prod.snd_zero] at h
  have cases' : (a,b) = ((1,0):V) ∨ (a,b) = ((0,1):V) ∨
      (a,b) = ((-1,0):V) ∨ (a,b) = ((0,-1):V) := by simp; omega
  rcases cases' with e|e|e|e
  · rw [e]; exact ⟨east⟩
  · rw [e]; exact ⟨north⟩
  · rw [e]; exact ⟨west⟩
  · rw [e]; exact ⟨south⟩

def Fan.detour {z : V} (d : Fan z) : Detour :=
  ⟨edge 0 z,sides d.a,sides d.b,sides d.c,fun i j k _ _ => d.sep i j k _ _⟩

theorem Fan.controls {z : V} (d : Fan z) {x : Env} (nn : ∀ e, 0 ≤ x e) :
    timeTo z x ≤ d.detour.best x := by
  have step := fun a b (s : adjacent a b) => edge_relax (X := weights) (ω := x) nn s
  have route_bound {n : ℕ} (q : Fin (n+1) → V) (h : follows z q) :
      timeTo z x ≤ ∑ j, x (sides q j) := by
    have b := telescope (f := fun y => timeTo y x) step h.2.2
    rw [h.2.1,h.1,time_first nn,sub_zero] at b
    exact b
  have b : timeTo z x ≤ timeTo 0 x + x (edge 0 z) := step _ _ d.adj
  rw [time_first nn,zero_add] at b
  exact le_min (le_min (le_min b (route_bound d.a d.ha)) (route_bound d.b d.hb))
    (route_bound d.c d.hc)

theorem step_second (k : ℕ) {z : V} (h : adjacent 0 z) (ν : Laws k) :
    Second (city ν.val) (timeTo z) ((81:ℝ)^2 * (k+3)) := by
  obtain ⟨d⟩ := has_fan h
  have each (p : Picks) : Second (city ν.val) (d.detour.sample p) ((k:ℝ)+3) := by
    refine selected_four (city_indep ν.val) (fun e f => (city_marginal ν.val e).trans
      (city_marginal ν.val f).symm) ?_ (q := d.detour.select p)
        (d.detour.separate p.1 p.2.1 p.2.2)
    unfold FourMoment
    simp_rw [city_marginal]
    exact ν.property.2.2
  have card : Fintype.card Picks = 81 := by decide
  have major : ∀ᵐ x ∂(city ν.val : Measure Env), 0 ≤ timeTo z x ∧
      timeTo z x ≤ ∑ p, d.detour.sample p x := by
    filter_upwards [city_pos ν] with x nn
    exact ⟨time_nn nn _,(d.controls nn).trans (d.detour.bound _ nn)⟩
  simpa only [card,Nat.cast_ofNat] using
    second_of_majorant _ each (measurable_time _) major

#print axioms step_second
end PolygonTests.Grid
