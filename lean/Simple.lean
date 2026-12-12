import Truncation

/-! A closed representative of the fast-crossing event. Excising a loop
preserves admissibility and does not increase the cost. The finite union
is closed on all real assignments and equals the event on nonnegative ones. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Classical Topology
noncomputable section
namespace PolygonTests.Grid

def pathCost {n : ℕ} (p : Fin (n+1) → V) (ω : Env) :=
  ∑ j : Fin n, ω (edge (p j.castSucc) (p j.succ))

def quick {n : ℕ} (g : V → V → ℝ) (r L : ℕ) (ω : Env) (p : Fin (n+1) → V) :=
  allowed r L 0 p ∧ pathCost p ω ≤ g (p 0) (p (Fin.last n))

variable {r L n : ℕ} {g : V → V → ℝ} {ω : Env}

theorem remove_loop {p : Fin (n+1) → V} (nn : ∀ e, 0 ≤ ω e)
    (hit : quick g r L ω p) {i j : Fin (n+1)} (ij : i < j) (eq : p i = p j) :
    ∃ m < n, ∃ q : Fin (m+1) → V, quick g r L ω q := by
  let d := j.val - i.val
  let m := n - d
  have dp : 0 < d := by unfold d; omega
  have dn : d ≤ n := by unfold d; omega
  have im : i.val ≤ m := by unfold m d; omega
  have add : m + d = n := Nat.sub_add_cancel dn
  have shift : i.val + d = j.val := by unfold d; omega
  let v : Fin (m+1) → Fin (n+1) := fun u =>
    ⟨if u.val < i.val then u.val else u.val+d,by split <;> omega⟩
  let e : Fin m → Fin n := fun u =>
    ⟨if u.val < i.val then u.val else u.val+d,by split <;> omega⟩
  let q := p ∘ v
  have a : q 0 = p 0 := by
    by_cases h : i.val = 0
    · have start : (0 : Fin (n+1)) = i := Fin.ext (by simpa using h.symm)
      have jump : v 0 = j := by apply Fin.ext; simp [v,h] at *; omega
      exact (congrArg p jump).trans (eq.symm.trans (congrArg p start.symm))
    · have start : v 0 = 0 := Fin.ext (by simp [v,show 0 < i.val by omega])
      exact congrArg p start
  have b : q (Fin.last m) = p (Fin.last n) := by
    have finish : v (Fin.last m) = Fin.last n := Fin.ext (by simp [v,not_lt.mpr im,add])
    exact congrArg p finish
  have left (u : Fin m) : q u.castSucc = p (e u).castSucc := rfl
  have right (u : Fin m) : q u.succ = p (e u).succ := by
    by_cases h : u.val+1 = i.val
    · have end1 : v u.succ = j := by
        apply Fin.ext
        simp only [v,Fin.val_succ]
        split <;> omega
      have end2 : (e u).succ = i := by
        apply Fin.ext
        simp only [e,Fin.val_succ]
        split <;> omega
      exact (congrArg p end1).trans (eq.symm.trans (congrArg p end2.symm))
    · have nojump : v u.succ = (e u).succ := by
        apply Fin.ext
        simp only [v,e,Fin.val_succ]
        split_ifs <;> omega
      exact congrArg p nojump
  have inj : Function.Injective e := by
    intro u w h
    have val := congrArg Fin.val h
    simp only [e] at val
    apply Fin.ext
    split_ifs at val <;> omega
  have le : pathCost q ω ≤ pathCost p ω := by
    let f : Fin n → ℝ := fun u => ω (edge (p u.castSucc) (p u.succ))
    calc
      _ = ∑ u, f (e u) := by unfold pathCost; exact sum_congr rfl fun u _ => by rw [left,right]
      _ = ∑ t ∈ univ.image e, f t := (sum_image inj.injOn).symm
      _ ≤ ∑ t, f t := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nn _)
  obtain ⟨⟨first,dist,box,adj⟩,cost⟩ := hit
  refine ⟨m,by omega,q,⟨by rwa [a],by rwa [a,b],fun u => box (v u),?_⟩,?_⟩
  · intro u
    rw [left,right]
    exact adj (e u)
  · rw [a,b]
    exact le.trans cost

theorem short_path (nn : ∀ e, 0 ≤ ω e) (h : ω ∈ fastSet g r L) :
    ∃ n : ℕ, ∃ p : Fin (n+1) → V, quick g r L ω p ∧ Function.Injective p := by
  have ex : ∃ n : ℕ, ∃ p : Fin (n+1) → V, quick g r L ω p := by
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨p,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨a,c⟩ := Set.mem_iUnion.mp h
    exact ⟨n,p,a,c⟩
  obtain ⟨p,hp⟩ := Nat.find_spec ex
  refine ⟨_,p,hp,fun i j e => ?_⟩
  rcases lt_trichotomy i j with l|l|l
  · obtain ⟨m,lt,t⟩ := remove_loop nn hp l e
    exact (Nat.find_min ex lt t).elim
  · exact l
  · obtain ⟨m,lt,t⟩ := remove_loop nn hp l e.symm
    exact (Nat.find_min ex lt t).elim

def window (r L : ℕ) : Finset V := moves ((r+1)*L) 0

theorem box_subset (hL : 0 < L) {x : V} (h : block L x ∈ moves r 0) :
    x ∈ window r L := by
  have interval (u : ℤ) (hu : u/(L : ℤ) ∈ Icc (0-(r : ℤ)) (0+r)) :
      u ∈ Icc (0-((↑((r+1)*L) : ℤ))) (0+↑((r+1)*L)) := by
    have pos : (0 : ℤ) < L := by omega
    obtain ⟨lo,hi⟩ := mem_Icc.mp hu
    have a := (Int.le_ediv_iff_mul_le pos).mp lo
    have b := (Int.ediv_le_iff_le_mul pos).mp hi
    rw [mem_Icc]
    push_cast
    constructor <;> linarith
  obtain ⟨a,b⟩ := mem_product.mp h
  exact mem_product.mpr ⟨interval _ a, interval _ b⟩

def finiteEvent (g : V → V → ℝ) (r L : ℕ) : Set Env :=
  ⋃ n ∈ range (window r L).card, ⋃ p : Fin (n+1) → window r L,
    ⋃ _ : allowed r L 0 (fun j => (p j).val),
      {ω | pathCost (fun j => (p j).val) ω ≤ g (p 0).val (p (Fin.last n)).val}

theorem finite_closed (g : V → V → ℝ) (r L : ℕ) : IsClosed (finiteEvent g r L) := by
  apply isClosed_biUnion_finset
  intro n _
  apply isClosed_iUnion_of_finite
  intro p
  apply isClosed_iUnion_of_finite
  intro _
  apply isClosed_le _ continuous_const
  exact continuous_finsetSum _ (fun _ _ => continuous_apply _)

theorem finite_iff (hL : 0 < L) (nn : ∀ e, 0 ≤ ω e) :
    ω ∈ fastSet g r L ↔ ω ∈ finiteEvent g r L := by
  constructor
  · intro h
    obtain ⟨n,p,⟨ok,cost⟩,inj⟩ := short_path nn h
    let q : Fin (n+1) → window r L := fun j => ⟨p j,box_subset hL (ok.2.2.1 j)⟩
    have bound := Fintype.card_le_of_injective q (fun i j e => inj (congrArg Subtype.val e))
    rw [Fintype.card_fin,Fintype.card_coe] at bound
    exact Set.mem_iUnion₂.mpr ⟨n,mem_range.mpr bound,
      Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨ok,cost⟩⟩⟩
  · intro h
    obtain ⟨n,_,h⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨p,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨ok,cost⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
      ⟨fun i => (p i).val,Set.mem_iUnion.mpr ⟨ok,cost⟩⟩⟩

theorem stable_lower {Law : Type} [TopologicalSpace Law]
    (env : Law → ProbabilityMeasure Env) (weak : Continuous env)
    (nn : ∀ ν, ∀ᵐ x ∂(env ν : Measure Env), ∀ e, 0 ≤ x e)
    (g : V → V → ℝ) (r : ℕ) (hL : 0 < L) {t : ℝ} (tp : 0 < t) :
    IsOpen {ν | (env ν : Measure Env).real (fastSet g r L) < t} := by
  have iff' (ν : Law) :
      (env ν : Measure Env).real (fastSet g r L) < t ↔
      (env ν : Measure Env) (finiteEvent g r L) < ENNReal.ofReal t := by
    have eq : (env ν : Measure Env) (fastSet g r L) =
        (env ν : Measure Env) (finiteEvent g r L) := by
      apply measure_congr
      filter_upwards [nn ν] with ω h
      exact finite_iff hL h
    rw [measureReal_def,eq, ← ENNReal.ofReal_lt_ofReal_iff tp,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply isOpen_iff_mem_nhds.mpr
  intro ν hv
  have le := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (weak.tendsto ν) (finite_closed g r L)
  have ev := eventually_lt_of_limsup_lt (lt_of_le_of_lt le ((iff' ν).mp hv))
  exact ev.mono fun η h => (iff' η).mpr h

#print axioms short_path
#print axioms stable_lower
end PolygonTests.Grid
