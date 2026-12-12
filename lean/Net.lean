import Shape

/-! The finite translating net in Lemma 3. The number of net points is
independent of L. Each centre cancels from the probability bound by iid. -/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology
namespace PolygonTests.Grid

theorem delta_symm (x y : V) : δ x y = δ y x := by
  have eq (a b : ℤ) : (a-b).natAbs = (b-a).natAbs := by omega
  exact congrArg₂ max (eq _ _) (eq _ _)

theorem centre {m : ℕ} (hm : 0 < m) (z : V) : block m (offset m z) = z := by
  have h := block_sub hm z (offset m z)
  rw [sub_self, show block m 0 = 0 by simp [block]] at h
  exact sub_eq_zero.mp h.symm

theorem net_point {B L : ℕ} (bp : 0 < B) (bl : B ≤ L)
    {a : V} (ha : block L a = 0) :
    ∃ z ∈ moves (2*B) 0, δ (offset (L/B) z) a ≤ L/B := by
  have lp := bp.trans_le bl
  have mp := Nat.div_pos bl bp
  have d : δ 0 a ≤ L := block_diam lp (by rw [ha]; simp [block])
  have size : L ≤ 2 * B * (L/B) := by
    have h := Nat.lt_div_mul_add (a := L) bp
    have f := Nat.mul_le_mul_right B (show 1 ≤ L/B from mp)
    rw [Nat.one_mul] at f
    rw [Nat.mul_assoc, Nat.mul_comm B (L/B), Nat.two_mul]
    omega
  have reach := reachable mp (d.trans size)
  rw [show block (L/B) 0 = 0 by simp [block]] at reach
  exact ⟨block (L/B) a,reach,block_diam mp (centre mp _)⟩

variable {Ω : Type} {X : Edge → Ω → ℝ} {M g : V → V → ℝ} {c ε : ℝ}

theorem outside_tail {v x : V} {ω : Ω} {k : ℕ}
    (inv : ∀ x y v, M (x-v) (y-v) = M x y)
    (enough : ω ∉ deviation (shift X v) M ε k) :
    |passage (shift X v) ω (x-v) - M v x| ≤ ε * δ v x + k := by
  have h : |passage (shift X v) ω (x-v) - M 0 (x-v)| ≤ ε * δ 0 (x-v) + k :=
    le_of_not_gt (fun gt => enough ⟨x-v,gt⟩)
  have e := inv v x v
  rw [sub_self] at e
  have d : δ 0 (x-v) = δ v x := by
    rw [delta_symm 0,delta_symm v]
    simp [δ]
  rwa [e,d] at h

theorem net_loss {v a b : V} {m k : ℕ} {ω : Ω}
    (gauge : Gauge M c) (inv : ∀ x y v, M (x-v) (y-v) = M x y)
    (ep : 0 < ε) (near : δ v a ≤ m)
    (enough : ω ∉ deviation (shift X v) M ε k)
    (quick : passage (shift X v) ω (b-v) - passage (shift X v) ω (a-v) ≤ g a b) :
    M a b ≤ g a b + (4*c + 2*ε)*m + ε * δ a b + 2*k := by
  have h1 := (abs_le.mp (outside_tail (x := b) inv enough)).1
  have h2 := (abs_le.mp (outside_tail (x := a) inv enough)).2
  have h3 := gauge.tri a v b
  have h4 := gauge.upper a v
  rw [delta_symm a v] at h4
  have h5 := gauge.upper v a
  have d1 : (δ v a : ℝ) ≤ m := by exact_mod_cast near
  have d2 : (δ v b : ℝ) ≤ m + (δ a b : ℝ) := by
    exact_mod_cast (triangle v a b).trans (Nat.add_le_add_right near _)
  linarith [mul_le_mul_of_nonneg_left d1 gauge.pos.le,
    mul_le_mul_of_nonneg_left d1 ep.le, mul_le_mul_of_nonneg_left d2 ep.le]

theorem net_cover {r B L k : ℕ}
    (gauge : Gauge M c) (inv : ∀ x y v, M (x-v) (y-v) = M x y)
    (ep : 0 < ε) (gap : ∀ x y, g x y + 4 * ε * δ x y ≤ M x y)
    (bp : 0 < B) (bl : B ≤ L) (rp : 0 < r)
    (fine : 4*c + 2*ε ≤ ε * B) (large : 2*(k : ℝ) < ε * L)
    {ω : Ω} (nn : ∀ e, 0 ≤ X e ω) (h : ω ∈ fast X g r L 0) :
    ω ∈ ⋃ z ∈ moves (2*B) 0, deviation (shift X (offset (L/B) z)) M ε k := by
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨q,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨ok,cost⟩ := Set.mem_iUnion.mp h
  obtain ⟨z,hz,near⟩ := net_point bp bl ok.1
  let v := offset (L/B) z
  refine Set.mem_iUnion₂.mpr ⟨z,hz,?_⟩
  by_contra enough
  let f := fun x => passage (shift X v) ω (x-v)
  have quick : f (q (Fin.last n)) - f (q 0) ≤ g (q 0) (q (Fin.last n)) :=
    (telescope (f := f) (X := X) (ω := ω) (anchored nn v) ok.2.2.2).trans cost
  have bound := net_loss gauge inv ep near enough quick
  have lb := gap (q 0) (q (Fin.last n))
  have far : (L : ℝ) ≤ δ (q 0) (q (Fin.last n)) := by
    rw [ok.2.1]
    exact_mod_cast (show L ≤ r * L by simpa using Nat.mul_le_mul_right L rp)
  have mesh : (4*c + 2*ε) * ↑(L/B) ≤ ε * L := by
    apply le_trans (mul_le_mul_of_nonneg_right fine (Nat.cast_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le L B) ep.le
  linarith [mul_le_mul_of_nonneg_left far ep.le]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem fast_vanish (hi : iIndepFun X μ) (hm : ∀ e, Measurable (X e))
    (iid : ∀ e f, μ.map (X e) = μ.map (X f)) (nn : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ X e ω)
    (shape : ShapeAtZero μ X M) (gauge : Gauge M c)
    (inv : ∀ x y v, M (x-v) (y-v) = M x y)
    (ep : 0 < ε) (gap : ∀ x y, g x y + 4 * ε * δ x y ≤ M x y)
    {r : ℕ} (rp : 0 < r) :
    Tendsto (fun L => μ.real (fast X g r L 0)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ lt => Eventually.of_forall
    (fun _ => lt.trans_le measureReal_nonneg),?_⟩
  intro t tp
  obtain ⟨B,hB⟩ := exists_nat_gt ((4*c + 2*ε) / ε)
  have cp := gauge.pos
  have bp : 0 < B := by
    exact_mod_cast (show (0 : ℝ) < B from lt_trans (by positivity) hB)
  have fine : 4*c + 2*ε ≤ ε * B := by
    rw [mul_comm ε (B : ℝ)]
    exact ((div_lt_iff₀ ep).mp hB).le
  let s := moves (2*B) 0
  have sp : 0 < s.card := by unfold s; rw [moves_card]; unfold D; positivity
  have realpos : (0 : ℝ) < s.card := by exact_mod_cast sp
  obtain ⟨k,hk⟩ := uniform_tail hi hm iid shape ep (div_pos tp realpos)
  obtain ⟨A,hA⟩ := exists_nat_gt (2*(k : ℝ) / ε)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop A] with L bl al
  have large : 2*(k : ℝ) < ε * L := by
    rw [mul_comm ε (L : ℝ)]
    exact (div_lt_iff₀ ep).mp (hA.trans_le (by exact_mod_cast al : (A : ℝ) ≤ L))
  let E := fun z => deviation (shift X (offset (L/B) z)) M ε k
  have sub : fast X g r L 0 ≤ᵐ[μ] ⋃ z ∈ s, E z := by
    filter_upwards [nn] with ω hω
    exact fun h => net_cover gauge inv ep gap bp bl rp fine large hω h
  calc
    _ ≤ μ.real (⋃ z ∈ s, E z) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)
    _ ≤ ∑ z ∈ s, μ.real (E z) := measureReal_biUnion_finset_le _ _
    _ < ∑ _z ∈ s, t / (s.card : ℝ) :=
      sum_lt_sum_of_nonempty (card_pos.mp sp) (fun z _ => hk (offset (L/B) z))
    _ = t := by rw [sum_const,nsmul_eq_mul]; field_simp

#print axioms fast_vanish
end PolygonTests.Grid
