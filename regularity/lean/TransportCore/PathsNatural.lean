import TransportCore.PathsFaces

/-! Structural identities at the source coefficient of a path. -/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp
open scoped Classical

variable {I K M V A : Type} [AddCommGroup M] [AddCommGroup V] [Ring A]
  {D : DGA A} {L : Shape D}

lemma post_gate (keep : I → Prop) (i : I) (f : M →+ V) (z : M) :
    post I K f (gate K keep i z) = gate K keep i (f z) := by
  unfold gate
  split
  · rw [post_root]
  · simp

lemma post_action (W : Left L M) (a b : A) (v : Chain I K M) :
    post I K (W.act (a*b)) v = post I K (W.act a) (post I K (W.act b) v) := by
  ext p;rw [post_apply,post_apply,post_apply,W.assoc]

lemma post_leibniz (W : Left L M) (a : A) (v : Chain I K M) :
    post I K W.d (post I K (W.act a) v) =
      post I K (W.act (D.d a)) v + post I K (W.act (D.s a)) (post I K W.d v) := by
  ext p;rw [post_apply,post_apply,W.leibniz,add_apply,post_apply,post_apply,post_apply]

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

lemma twist_post (f : M →+ V) (v : Chain I K M) :
    E.twist I V (post I K f v) = post I K f (E.twist I M v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | start i z => rw [post_root,E.twist_root,E.twist_root,post_root]
  | cons i k v ih => rw [post_prepend,E.twist_prepend,E.twist_prepend,post_prepend,ih]

lemma arrows_post (f : M →+ V) (v : Chain I K M) :
    E.arrows I V (post I K f v) = post I K f (E.arrows I M v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | start i z => rw [post_root,E.arrows_root,E.arrows_root,map_zero]
  | cons i k v ih =>
    rw [post_prepend,E.arrows_prepend,E.arrows_prepend,map_add,post_prepend,post_prepend,
      E.twist_post,ih]

lemma fuse_post (i : I) (a : A) (f : M →+ V) (v : Chain I K M) :
    E.fuse keep i a (post I K f v) = post I K f (E.fuse keep i a v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | start j z => rw [post_root,E.fuse_root,E.fuse_root,map_zsmul,post_gate]
  | cons j k v _ => rw [post_prepend,E.fuse_prepend,E.fuse_prepend,post_prepend]

lemma inner_post (f : M →+ V) (v : Chain I K M) :
    E.inner keep (post I K f v) = post I K f (E.inner keep v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | start i z => rw [post_root,E.inner_root,E.inner_root,map_zero]
  | cons i k v ih =>
    rw [post_prepend,E.inner_prepend,E.inner_prepend,map_sub,map_neg,post_prepend,E.fuse_post,ih]

lemma first_gate (i : I) (z : M) : E.first W I (gate K keep i z) = 0 := by
  unfold gate
  split
  · exact E.first_root _ _ _
  · simp

lemma first_fuse (i : I) (a : A) (v : Chain I K M) :
    E.first W I (E.fuse keep i a v) = E.first W I (post I K (W.act a) v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | start j z => rw [E.fuse_root,map_zsmul,E.first_gate,smul_zero,post_root,E.first_root]
  | cons j k v _ => rw [E.fuse_prepend,E.first_prepend,post_prepend,E.first_prepend,post_action]

lemma first_inner (v : Chain I K M) :
    E.first W I (E.inner keep v) = -E.horiz W keep (E.first W I v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b,neg_add]
  | start j z => rw [E.inner_root,E.first_root,map_zero,map_zero,neg_zero]
  | cons j k v _ =>
    rw [E.inner_prepend,map_sub,map_neg,E.first_fuse,E.first_prepend,E.first_prepend,
      horiz,AddMonoidHom.add_apply,E.inner_post,neg_add,sub_eq_add_neg]

lemma first_tensor (v : Chain I K M) :
    E.first W I (E.tensor W I v) = E.tensor W I (E.first W I v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | start j z =>
    rw [E.tensor_eq,E.arrows_root,zero_add,post_root,E.twist_root,E.first_root,E.first_root,map_zero]
  | cons j k v _ =>
    rw [E.tensor_eq,E.tensor_eq,E.arrows_prepend,post_prepend,E.twist_prepend,map_add,map_add,
      E.first_prepend,E.first_prepend,E.first_prepend,E.first_prepend,E.arrows_post,
      post_leibniz,map_add]
    simp only [E.twist_post]
    abel

end Alphabet
end FiniteOrderTools.Paths
