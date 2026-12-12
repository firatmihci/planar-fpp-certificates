import Lattice
import Mathlib.Probability.Independence.InfinitePi

/-!
Translation invariance transfers a single numerical test to every cell. In
one_box_lower the unused indices of Edge are also iid, which is harmless on
the product space since they are never read. No separate stationarity axiom.
-/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology
namespace PolygonTests.Grid

def offset (L : ℕ) (z : V) : V := (z.1*L,z.2*L)
def translate (v : V) (e : Edge) : Edge := (e.1+v,e.2+v)

theorem block_sub {L : ℕ} (hL : 0 < L) (z x : V) :
    block L (x - offset L z) = block L x - z := by
  have hn : (L : ℤ) ≠ 0 := by omega
  simp [block,offset,Int.sub_mul_ediv_right _ _ hn]
  rfl

theorem edge_sub (x y v : V) : translate v (edge (x-v) (y-v)) = edge x y := by
  simp [translate,edge, apply_ite]
  split <;> simp

theorem recenter {n r L : ℕ} {z : V} {q : Fin (n+1) → V}
    (hL : 0 < L) (h : allowed r L z q) :
    allowed r L 0 (fun j => q j - offset L z) := by
  refine ⟨by rw [block_sub hL,h.1,sub_self],?_,?_,?_⟩
  · simpa only [δ,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] using h.2.1
  · intro j
    rw [block_sub hL]
    have hj := h.2.2.1 j
    simp only [moves,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]
      at hj ⊢
    omega
  · intro j
    simpa only [adjacent,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] using h.2.2.2 j

variable {Ω : Type} {X : Edge → Ω → ℝ} {g : V → V → ℝ} {c : ℝ} {r L : ℕ}

theorem fast_subset (hL : 0 < L)
    (inv : ∀ x y v, g (x-v) (y-v) = g x y) (z : V) :
    fast X g r L z ⊆ fast (fun e => X (translate (offset L z) e)) g r L 0 := by
  intro ω h
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨q,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨hq,hcost⟩ := Set.mem_iUnion.mp h
  refine Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨fun j => q j - offset L z,
    Set.mem_iUnion.mpr ⟨recenter hL hq,?_⟩⟩⟩
  simpa only [Set.mem_ofPred_eq,edge_sub,inv] using hcost

noncomputable def fastSet (g : V → V → ℝ) (r L : ℕ) :=
  fast (fun e (x : Edge → ℝ) => x e) g r L 0

theorem measurable_fastSet (g : V → V → ℝ) (r L : ℕ) :
    MeasurableSet (fastSet g r L) := by
  obtain ⟨t,ht,eq⟩ := fast_uses (fun e (x : Edge → ℝ) => x e) g r L 0
  rw [fastSet,eq]
  exact ht.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem fast_preimage (X : Edge → Ω → ℝ) (g : V → V → ℝ) (r L : ℕ) :
    fast X g r L 0 = (fun ω e => X e ω) ⁻¹' fastSet g r L := by
  simp only [fastSet,fast,Set.preimage_iUnion,Set.preimage_ofPred_eq]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem one_to_all (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (iid : ∀ e f, μ.map (X e) = μ.map (X f))
    (inv : ∀ x y v, g (x-v) (y-v) = g x y) (hL : 0 < L) (z : V) :
    μ.real (fast X g r L z) ≤ μ.real (fast X g r L 0) := by
  let f := translate (offset L z)
  have inj : Function.Injective f := by
    intro x y he
    have a := congrArg Prod.fst he
    have b := congrArg Prod.snd he
    exact Prod.ext (add_right_cancel a) (add_right_cancel b)
  let Y := fun e => X (f e)
  have hi' : iIndepFun Y μ := hi.precomp inj
  have hm' : ∀ e, Measurable (Y e) := fun e => hm (f e)
  have eq : μ.map (fun ω e => Y e ω) = μ.map (fun ω e => X e ω) := by
    rw [hi'.map_fun_eq_infinitePi_map hm',hi.map_fun_eq_infinitePi_map hm]
    exact congrArg Measure.infinitePi (funext fun e => iid (f e) e)
  have prob := congrArg (fun ν : Measure (Edge → ℝ) => ν (fastSet g r L)) eq
  rw [Measure.map_apply (measurable_pi_iff.mpr hm') (measurable_fastSet g r L),
      Measure.map_apply (measurable_pi_iff.mpr hm) (measurable_fastSet g r L),
      ← fast_preimage, ← fast_preimage] at prob
  apply le_trans (measureReal_mono (fast_subset hL inv z) (measure_ne_top μ _))
  exact le_of_eq (congrArg ENNReal.toReal prob)

/-- The single-box criterion of Lemma 2 on ℤ². -/
theorem one_box_lower (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (iid : ∀ e f, μ.map (X e) = μ.map (X f))
    (nn : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ X e ω) (hg : Gauge g c)
    (inv : ∀ x y v, g (x-v) (y-v) = g x y)
    (hr : 4 ≤ r) (hL : 0 < L)
    (small : μ.real (fast X g r L 0) ≤ (1 / (4 * (D r : ℝ)))^(r * D r))
    (z : V) {m : ℝ}
    (limit : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => passage X ω (n • z) / n) atTop (𝓝 m)) :
    (1 - 4 / (r : ℝ)) * g 0 z ≤ m :=
  ray_lower hi hm nn hg hr hL (fun a => (one_to_all hi hm iid inv hL a).trans small) z limit

#print axioms one_to_all
#print axioms one_box_lower
end PolygonTests.Grid
