import FiniteDirect.Order
import FiniteDirect.FastGrid
import FiniteDirect.FastCoverBase

/-! Small boxes on the boundary of a cube give a finite refinement and
a subordinate partition in which sets of the same color are disjoint. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast.Grid
open Set Hur.SphereGlue

variable {i : ℕ} {X J : Type} [TopologicalSpace X]

structure Partition (i : ℕ) (V : J → Set X) where
  κ : Type
  [finite : Fintype κ]
  lab : κ → J
  color : κ → Fin (i+1)
  U : κ → Set X
  opened : ∀ b, IsOpen (U b)
  refines : ∀ b, U b ⊆ V (lab b)
  same : ∀ {b d x}, x ∈ U b → x ∈ U d → color b = color d → b = d
  p : PartitionOfUnity κ X univ
  sub : p.IsSubordinate U

attribute [instance] Partition.finite

omit [FiniteDirect.Regularity] in
lemma refine_grid [CompactSpace X] [NormalSpace X] [ParacompactSpace X]
    (f : X → Fin (i+1) → ℝ) (hf : Continuous f) (he : Function.Injective f)
    (hu : ∀ x, ∃ j, |f x j| = 1)
    (V : J → Set X) (ho : ∀ j, IsOpen (V j)) (hc : univ ⊆ ⋃ j, V j) :
    Nonempty (Partition i V) := by
  classical
  have h := (hf.isClosedEmbedding he).isEmbedding.isInducing
  choose W hW hWV using fun j => h.isOpen_iff.mp (ho j)
  have hw : range f ⊆ ⋃ j, W j := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hc (mem_univ x))
    exact mem_iUnion.mpr ⟨j, show x ∈ f ⁻¹' W j from (hWV j).symm ▸ hj⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric (isCompact_range hf) hW hw
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let N := m+1
  have hN : 0 < (N : ℝ) := by unfold N; positivity
  have hs : 1/(N : ℝ) < δ := by simpa only [N,Nat.cast_add,Nat.cast_one] using hm
  let B := {b : Box i // (f ⁻¹' region N b).Nonempty}
  let U : B → Set X := fun b => f ⁻¹' region N b.val
  have hU (b : B) : IsOpen (U b) := (region_open N b.val).preimage hf
  have huB : univ ⊆ ⋃ b, U b := by
    intro x _
    obtain ⟨b,hb⟩ := covers N (hu x)
    exact mem_iUnion.mpr ⟨⟨b,x,hb⟩,hb⟩
  have hl (b : B) : ∃ j, U b ⊆ V j := by
    obtain ⟨x,hx⟩ := b.property
    obtain ⟨j,hj⟩ := hd (f x) (mem_range_self x)
    refine ⟨j,?_⟩
    rw [← hWV]
    intro y hy
    exact hj (Metric.mem_ball.mpr ((small hN hy hx).trans hs))
  choose lab hlab using hl
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover U hU huB
  let u : ↥s → Set X := fun b => U b.val
  have cover : univ ⊆ ⋃ b, u b := by
    intro x hx
    obtain ⟨b,hb,hx'⟩ := mem_iUnion₂.mp (hs' hx)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hx'⟩
  obtain ⟨p,hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ u
    (fun b => hU _) cover
  exact ⟨{ κ := ↥s
           lab := fun b => lab b.val
           color := fun b => b.val.val.1
           U := u
           opened := fun b => hU _
           refines := fun b => hlab _
           same := fun ha hb e => Subtype.ext (Subtype.ext (separate ha hb e))
           p := p
           sub := hp }⟩

/-- Divide round sphere coordinates by their maximum absolute value. -/
private def v (x : Edge i) : Fin (i+1) → ℝ :=
  EuclideanSpace.equiv (Fin (i+1)) ℝ (sphereHomeo i x).val

omit [FiniteDirect.Regularity] in
private lemma v_unit (x : Edge i) :
    ‖(EuclideanSpace.equiv (Fin (i+1)) ℝ).symm (v x)‖ = 1 := by
  rw [v, ContinuousLinearEquiv.symm_apply_apply]
  exact mem_sphere_zero_iff_norm.mp (sphereHomeo i x).property

omit [FiniteDirect.Regularity] in
private lemma v_pos (x : Edge i) : 0 < ‖v x‖ := by
  apply norm_pos_iff.mpr
  intro h
  have q := v_unit x
  simp [h] at q

private def cube (x : Edge i) : Fin (i+1) → ℝ := ‖v x‖⁻¹ • v x

omit [FiniteDirect.Regularity] in
private lemma cube_unit (x : Edge i) : ∃ j, |cube x j| = 1 := by
  obtain ⟨j,hj⟩ := (IsGreatest.pi_norm (cube x)).1
  change ‖cube x j‖ = ‖cube x‖ at hj
  refine ⟨j,?_⟩
  rw [← Real.norm_eq_abs, hj, cube, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
    (v_pos x).le), inv_mul_cancel₀ (v_pos x).ne']

omit [FiniteDirect.Regularity] in
private lemma cube_injective : Function.Injective (cube (i := i)) := by
  intro x y e
  let a := (EuclideanSpace.equiv (Fin (i+1)) ℝ).symm
  have h (t : Edge i) : ‖a (cube t)‖ = ‖v t‖⁻¹ := by
    rw [cube,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (v_pos t).le),
      show ‖a (v t)‖ = 1 from v_unit t,mul_one]
  have d : ‖v x‖⁻¹ = ‖v y‖⁻¹ := by rw [← h,← h,e]
  rw [cube,cube,d] at e
  have q : v x = v y := smul_right_injective _ (inv_ne_zero (v_pos y).ne') e
  exact (sphereHomeo i).injective (Subtype.ext
    ((EuclideanSpace.equiv (Fin (i+1)) ℝ).injective q))

omit [FiniteDirect.Regularity] in
theorem edge_partition (V : J → Set (Edge i)) (ho : ∀ j, IsOpen (V j))
    (hc : univ ⊆ ⋃ j, V j) : Nonempty (Partition i V) := by
  let _ : CompactSpace (Edge i) := (sphereHomeo i).symm.compactSpace
  have hv : Continuous (v (i := i)) :=
    (EuclideanSpace.equiv (Fin (i+1)) ℝ).continuous.comp
      (continuous_subtype_val.comp (sphereHomeo i).continuous)
  have h : Continuous (cube (i := i)) :=
    (hv.norm.inv₀ fun x => (v_pos x).ne').smul hv
  exact refine_grid cube h cube_injective cube_unit V ho hc

end FiniteOrderTools.FiniteGerms.Fast.Grid
