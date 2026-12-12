import Std

/-!
ProofAtlas 326. Integer certificates for the numerical inequalities used
in the crossing argument. These are homogeneous after clearing denominators.
This file does not formalize probability, convergence, or the shape theorem.
-/
namespace PolygonTests

-- A segment contributes at least r units of g norm in units of c L.
-- At most count / r departures can be bad.
theorem badLoss (r count bad S : Nat)
    (few : bad * r ≤ count) (length : count * r ≤ S) :
    (2 * bad * r) * r ≤ 2 * S := by
  calc
    _ = 2 * ((bad * r) * r) := by ac_rfl
    _ ≤ 2 * (count * r) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right r few)
    _ ≤ _ := Nat.mul_le_mul_left 2 length

-- The uncharged part beyond the fixed end correction has norm ≤ 2 count.
theorem skipped (r count S : Nat) (length : count * r ≤ S) :
    r * (2 * count) ≤ 2 * S := by
  calc
    _ = 2 * (count * r) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 2 length

-- If r T ≥ (r-2) S and r X ≤ (r+2) S, the resulting inequality
-- is r T ≥ (r-4) X. X excludes the fixed end correction.
theorem crossing (r T X S : Nat) (hr : 4 ≤ r)
    (cost : (r-2)*S ≤ r*T) (distance : r*X ≤ (r+2)*S) :
    (r-4)*X ≤ r*T := by
  have key : (r-4)*(r+2) ≤ r*(r-2) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hr
    rw [ha, show 4+a-4 = a by omega, show 4+a-2 = 2+a by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm a 4, Nat.mul_comm a 2]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
  calc
    _ = (r-4)*(r*X) := by ac_rfl
    _ ≤ (r-4)*((r+2)*S) := Nat.mul_le_mul_left _ distance
    _ = (r-4)*(r+2)*S := by ac_rfl
    _ ≤ r*(r-2)*S := Nat.mul_le_mul_right S key
    _ = r*((r-2)*S) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left r cost

theorem sandwich (r : Nat) (hr : 5 ≤ r) :
    (r-5)*r + 4 = (r-4)*(r-1) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hr
  rw [ha, show 5+a-5 = a by omega, show 5+a-4 = 1+a by omega,
      show 5+a-1 = 4+a by omega]
  simp only [Nat.add_mul, Nat.mul_add,Nat.one_mul,Nat.mul_comm a 5,Nat.mul_comm a 4]
  omega

-- n = 10^11, K = 3, |w|₁ = 200, m = 201, W = [-202,202]^2.
-- The cost of the axis path is at most 200 * 1001 / 1000.
theorem upperExample :
    let n : Nat := 10^11
    let M := 2 * 405 * 404
    200*1001*(3*n) + M*1000 + 162*3*200*M*3000 < 201*1000*(3*n) := by
  decide +kernel

#print axioms crossing
#print axioms sandwich
end PolygonTests

#print axioms PolygonTests.badLoss
#print axioms PolygonTests.skipped
#print axioms PolygonTests.upperExample
