import PathsInternal

/-! The two-sided bar differential squares to zero on the admissible
subgroup, also on paths with repeated objects. -/

noncomputable section
namespace HaefligerThurston.Paths.Alphabet
open Wall Refinement Finsupp
open scoped Classical

variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D}
  (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

lemma length_tensor (u : Chain I K M) :
    E.lengthSign I M (E.tensor W I u) = E.tensor W I (E.lengthSign I M u) := by
  apply each_eq ((E.lengthSign I M).comp (E.tensor W I)) ((E.tensor W I).comp (E.lengthSign I M))
  intro p _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,E.lengthSign_line (E.tensor_single W _ _),
    E.lengthSign_line (line_single p (u p)),sign_natural]

lemma length_post (f : M →+ M) (u : Chain I K M) :
    E.lengthSign I M (post I K f u) = post I K f (E.lengthSign I M u) := by
  apply each_eq ((E.lengthSign I M).comp (post I K f)) ((post I K f).comp (E.lengthSign I M))
  intro p _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,post_single,E.lengthSign_single,
    E.lengthSign_single,sign_natural,post_single]

lemma length_first (u : Chain I K M) :
    E.lengthSign I M (E.first W I u) = -E.first W I (E.lengthSign I M u) := by
  induction u using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c,neg_add]
  | start i z => rw [E.lengthSign_root,E.first_root,map_zero,neg_zero]
  | cons i k v _ =>
    rw [E.first_prepend,E.lengthSign_prepend,map_neg,E.first_prepend,neg_neg,E.length_post]

lemma length_fuse (i : I) (a : A) (u : Chain I K M) :
    E.lengthSign I M (E.fuse keep i a u) = E.fuse keep i a (E.lengthSign I M u) := by
  induction u using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c]
  | start j z =>
    rw [E.fuse_root,E.lengthSign_root,E.fuse_root,map_zsmul]
    unfold gate;split
    · rw [E.lengthSign_root]
    · simp
  | cons j k v _ =>
    rw [E.fuse_prepend,E.lengthSign_prepend,E.lengthSign_prepend,map_neg,E.fuse_prepend]

lemma length_inner (u : Chain I K M) :
    E.lengthSign I M (E.inner keep u) = -E.inner keep (E.lengthSign I M u) := by
  induction u using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c,neg_add]
  | start i z => rw [E.lengthSign_root,E.inner_root,map_zero,neg_zero]
  | cons i k v ih =>
    rw [E.inner_prepend,map_sub,map_neg,E.length_fuse,E.lengthSign_prepend,ih,map_neg,
      E.lengthSign_prepend,map_neg,E.inner_prepend,neg_neg,neg_neg]

lemma length_horiz (u : Chain I K M) :
    E.lengthSign I M (E.horiz W keep u) = -E.horiz W keep (E.lengthSign I M u) := by
  rw [horiz,AddMonoidHom.add_apply,map_add,E.length_first,E.length_inner,
    AddMonoidHom.add_apply,neg_add]

theorem boundary_sq {u : Chain I K M} (e : u ∈ legal K M keep) :
    E.boundary W keep (E.boundary W keep u) = 0 := by
  rw [E.boundary_eq W keep u,map_add,E.boundary_eq,E.boundary_eq,E.horiz_sq W e,
    zero_add,E.tensor_horiz,E.length_horiz,← E.length_tensor,E.tensor_square,
    map_zero,map_zero,add_zero,neg_add_cancel]

end HaefligerThurston.Paths.Alphabet
