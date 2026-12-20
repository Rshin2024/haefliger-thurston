import Range.QGlue
import FiniteCritical.ComponentStraight

/-! # Pasting compactly supported permutations at a finite differentiability order -/
noncomputable section
namespace HTRange.Gluing
open Critical Component Shift Filter Equiv Metric
open HTFirst.Local (glue glue_on glue_off)
open scoped ContDiff Topology

variable {I P V : Type} [TopologicalSpace P] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℕ}

def move (f : I → Perm V) (x : V) := x + glue (fun i => Pack.disp (f i)) x

variable {S : I → Set V} {f g : I → Perm V}

omit [NormedSpace ℝ V] in
theorem on_set (sep : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hs : ∀ i, Supported (S i) (f i)) {i : I} {x : V} (hx : x ∈ S i) :
    move f x = f i x := by
  have ho (j : I) (z : V) (hz : z ∉ S j) : Pack.disp (f j) z = 0 :=
    sub_eq_zero.mpr (hs j z hz)
  rw [move,glue_on _ S sep ho hx, Pack.disp,Pi.sub_apply,id_eq]
  abel

omit [NormedSpace ℝ V] in
theorem outside (hs : ∀ i, Supported (S i) (f i)) {x : V} (hx : ∀ i, x ∉ S i) :
    move f x = x := by
  have ho (j : I) (z : V) (hz : z ∉ S j) : Pack.disp (f j) z = 0 :=
    sub_eq_zero.mpr (hs j z hz)
  rw [move,glue_off _ S ho hx,add_zero]

omit [NormedSpace ℝ V] in
theorem left (sep : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hs : ∀ i, Supported (S i) (f i)) (ks : ∀ i, Supported (S i) (g i))
    (inv : ∀ i x, g i (f i x) = x) (x : V) : move g (move f x) = x := by
  by_cases h : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := h
    rw [on_set sep hs hi,on_set sep ks ((hs i).maps hi),inv]
  · have hn : ∀ i, x ∉ S i := fun i hi => h ⟨i,hi⟩
    rw [outside hs hn,outside ks hn]

def paste (sep : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hs : ∀ i, Supported (S i) (f i)) : Perm V where
  toFun := move f
  invFun := move (fun i => (f i)⁻¹)
  left_inv := left sep hs (fun i => (hs i).inv) (fun i => (f i).symm_apply_apply)
  right_inv := left sep (fun i => (hs i).inv) hs (fun i => (f i).apply_symm_apply)

def SmallTail (r : ℕ) (F : I → P → Perm V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ t, Pack.Size r ε (Pack.disp (F i t))

variable {F : I → P → Perm V} [FiniteDimensional ℝ V]

theorem SmallTail.inv (hr : 1 ≤ r) (reg : ∀ i, Family r (F i))
    (h : SmallTail r F) : SmallTail r (fun i t => (F i t)⁻¹) := by
  intro ε he
  rcases subsingleton_or_nontrivial V with hv|hv
  · refine Eventually.of_forall fun i t j _ x => ?_
    have eq : iteratedFDeriv ℝ j (Pack.disp (F i t)⁻¹) x = 0 :=
      ContinuousMultilinearMap.ext fun _ => hv.elim _ _
    rw [eq, norm_zero]
    exact he.le
  let C := 2 * Calculus.cost r
  have hc : 0 < C := mul_pos (by norm_num)
      (zero_lt_one.trans_le (Calculus.cost_ge r))
  let a := min 1 ε / C
  have ha : 0 < a := div_pos (lt_min zero_lt_one he) hc
  have eq : C * a = min 1 ε := mul_div_cancel₀ _ hc.ne'
  filter_upwards [h a ha] with i hi
  intro t j hj x
  have v := Pack.inv_bound hr ((reg i).jets.regular t)
    (Pack.size_iff.mp (hi t)) (eq.trans_le (min_le_left _ _))
  exact (Pack.size_iff.mpr v j hj x).trans (eq.trans_le (min_le_right _ _))

theorem move_jets (closed : ∀ i, IsClosed (S i))
    (sep : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hs : ∀ i t, Supported (S i) (F i t))
    (reg : ∀ i, Family r (F i)) (small : SmallTail r F) :
    Jets r (fun t => move (fun i => F i t)) := by
  have h := disjoint_jets r S closed sep (fun i t => Pack.disp (F i t))
    (fun i => (reg i).displacement) (fun i t x hx => sub_eq_zero.mpr (hs i t x hx)) small
  exact (Jets.const contDiff_id).add h

theorem placed (hr : 1 ≤ r) (closed : ∀ i, IsClosed (S i))
    (sep : Pairwise (fun i j => Disjoint (S i) (S j)))
    {K : Set V} (hc : IsCompact K) (cover : ∀ i, S i ⊆ K)
    (hs : ∀ i t, Supported (S i) (F i t))
    (reg : ∀ i, Family r (F i)) (small : SmallTail r F) :
    ∃ u : P → Perm V, Family r u ∧ (∀ t, Supported K (u t)) ∧
      (∀ i t x, x ∈ S i → u t x = F i t x) ∧
      ∀ t x, (∀ i, x ∉ S i) → u t x = x := by
  let u := fun t => paste sep (fun i => hs i t)
  have away (t : P) (x : V) (hx : ∀ i, x ∉ S i) : u t x = x :=
    outside (fun i => hs i t) hx
  have supp (t : P) : Supported K (u t) :=
    fun x hx => away t x (fun i hi => hx (cover i hi))
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : V)
  have hu := move_jets closed sep hs reg small
  have hv := move_jets closed sep (fun i t => (hs i t).inv) (fun i => (reg i).inv)
    (SmallTail.inv hr reg small)
  exact ⟨u,⟨⟨R,fun t => (supp t).mono hR⟩,hu,fun t => hv.regular t⟩,supp,
     fun i t x hx => on_set sep (fun j => hs j t) hx,away⟩

end HTRange.Gluing
