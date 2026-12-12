import Crossing
import Independent

open Filter MeasureTheory ProbabilityTheory Finset
namespace PolygonTests.Grid

abbrev V := ℤ × ℤ
abbrev Edge := V × V

/-- Undirected edges have a single representative. Unused indices in Edge
may be filled with deterministic random variables. -/
def edge (x y : V) : Edge :=
  if x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2) then (x,y) else (y,x)

theorem edge_symm (x y : V) : edge x y = edge y x := by
  unfold edge
  split <;> split <;> first | rfl | have : x = y := Prod.ext (by omega) (by omega); rw [this]

def δ (x y : V) : ℕ := max (x.1-y.1).natAbs (x.2-y.2).natAbs
def block (L : ℕ) (x : V) : V := (x.1/L, x.2/L)
def moves (r : ℕ) (z : V) : Finset V :=
  (Icc (z.1-r) (z.1+r)) ×ˢ (Icc (z.2-r) (z.2+r))
def D (r : ℕ) := (2*r+1)^2
abbrev Shade (r : ℕ) := Fin (2*r+1) × Fin (2*r+1)
def tint (r : ℕ) (x : ℤ) : Fin (2*r+1) :=
  ⟨(x % (2*(r : ℤ)+1)).toNat, by
    have := Int.emod_lt_of_pos x (show (0 : ℤ) < 2*r+1 by omega)
    omega⟩
def color (r : ℕ) (z : V) : Shade r := (tint r z.1, tint r z.2)

/-- The region is a superset of the undirected internal edges of W(z).
We only need the first (canonical) endpoint here. -/
def region (r L : ℕ) (z : V) : Set Edge := {e | block L e.1 ∈ moves r z}

theorem moves_card (r : ℕ) (z : V) : (moves r z).card = D r := by
  have len (t : ℤ) : (t + r + 1 - (t - r)).toNat = 2*r+1 := by omega
  simp only [moves,card_product,Int.card_Icc,len,D,pow_two]

theorem palette_card (r : ℕ) : Fintype.card (Shade r) = D r := by
  simp [Shade,D,pow_two]

private theorem unique_tint {x y t : ℤ} {r : ℕ} (h : tint r x = tint r y)
    (hx : t ∈ Icc (x-r) (x+r)) (hy : t ∈ Icc (y-r) (y+r)) : x = y := by
  rw [mem_Icc] at hx hy
  have pos : (0 : ℤ) < 2*r+1 := by omega
  have a := Int.emod_nonneg x pos.ne'
  have b := Int.emod_nonneg y pos.ne'
  have eq := congrArg Fin.val h
  simp only [tint] at eq
  have e : x ≡ y [ZMOD (2*r+1)] := by
    change x % (2*(r : ℤ)+1) = y % (2*(r : ℤ)+1)
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e.dvd (by omega)
  omega

theorem regions_disjoint {r L : ℕ} (u v : V)
    (same : color r u = color r v) (ne : u ≠ v) :
    Disjoint (region r L u) (region r L v) := by
  refine Set.disjoint_left.mpr fun e he he' => ne ?_
  obtain ⟨a,b⟩ := mem_product.mp (show block L e.1 ∈ moves r u from he)
  obtain ⟨a',b'⟩ := mem_product.mp (show block L e.1 ∈ moves r v from he')
  exact Prod.ext (unique_tint (congrArg Prod.fst same) a a')
    (unique_tint (congrArg Prod.snd same) b b')

theorem triangle (x y z : V) : δ x z ≤ δ x y + δ y z := by
  have h (a b c : ℤ) : (a-c).natAbs ≤ (a-b).natAbs + (b-c).natAbs := by omega
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  unfold δ
  omega

private theorem index_bound {x y : ℤ} {L r : ℕ} (hL : 0 < L)
    (h : (x-y).natAbs ≤ r*L) : y/(L : ℤ) ∈ Icc (x/L-r) (x/L+r) := by
  have pos : (0 : ℤ) < L := by omega
  have h1 : x ≤ y + (r : ℤ)*L := by omega
  have h2 : y ≤ x + (r : ℤ)*L := by omega
  have h3 := Int.ediv_le_ediv pos h1
  have h4 := Int.ediv_le_ediv pos h2
  rw [Int.add_mul_ediv_right _ _ pos.ne'] at h3 h4
  rw [mem_Icc]
  omega

theorem reachable {x y : V} {r L : ℕ} (hL : 0 < L)
    (h : δ x y ≤ r*L) : block L y ∈ moves r (block L x) := by
  exact mem_product.mpr ⟨index_bound hL (max_le_iff.mp h).1,
    index_bound hL (max_le_iff.mp h).2⟩

private theorem one_block {x y : ℤ} {L : ℕ} (hL : 0 < L)
    (e : x / (L : ℤ) = y / L) : (x-y).natAbs ≤ L := by
  have pos : (0 : ℤ) < L := by omega
  have a := Int.ediv_mul_le x pos.ne'
  have b := Int.ediv_mul_le y pos.ne'
  have c := Int.lt_ediv_add_one_mul_self x pos
  have d := Int.lt_ediv_add_one_mul_self y pos
  rw [e] at a c
  rw [add_mul,one_mul] at c d
  omega

theorem block_diam {x y : V} {L : ℕ} (hL : 0 < L)
    (e : block L x = block L y) : δ x y ≤ L :=
  max_le (one_block hL (congrArg Prod.fst e)) (one_block hL (congrArg Prod.snd e))

end PolygonTests.Grid
