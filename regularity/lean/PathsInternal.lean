import PathsHorizontal

/-! Square and naturality of the internal differential. -/

noncomputable section
namespace HaefligerThurston.Paths.Alphabet
open Wall Refinement Finsupp

variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D}
  (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

lemma twist_twice (v : Chain I K M) : E.twist I M (E.twist I M v) = v := by
  induction v using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c]
  | start i z => rw [E.twist_root,E.twist_root]
  | cons i k u ih => rw [E.twist_prepend,E.twist_prepend,D.involutive,ih]

lemma twist_arrows (v : Chain I K M) :
    E.arrows I M (E.twist I M v) = -E.twist I M (E.arrows I M v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c,neg_add]
  | start i z => rw [E.twist_root,E.arrows_root,map_zero,neg_zero]
  | cons i k u ih =>
    rw [E.twist_prepend,E.arrows_prepend,E.arrows_prepend,map_add,E.twist_prepend,
      E.twist_prepend,D.degree,ih,map_neg,AddMonoidHom.neg_apply,map_neg,neg_add]

lemma arrows_square (v : Chain I K M) : E.arrows I M (E.arrows I M v) = 0 := by
  induction v using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c,zero_add]
  | start i z => rw [E.arrows_root,map_zero]
  | cons i k u ih =>
    rw [E.arrows_prepend,map_add,E.arrows_prepend,E.arrows_prepend,D.square,map_zero,
      AddMonoidHom.zero_apply,zero_add,ih,map_zero,add_zero,E.twist_arrows,map_neg,neg_add_cancel]

lemma tensor_square (v : Chain I K M) : E.tensor W I (E.tensor W I v) = 0 := by
  have q : post I K W.d (post I K W.d v) = 0 := by
    ext p;rw [post_apply,post_apply,W.square,Finsupp.zero_apply]
  rw [E.tensor_eq W v,map_add,E.tensor_eq,E.tensor_eq,E.arrows_square,zero_add,E.twist_arrows,
    ← E.arrows_post,← E.twist_post,q,map_zero,map_zero,add_zero,add_neg_cancel]

lemma twist_fuse (i : I) (a : A) (v : Chain I K M) :
    E.twist I M (E.fuse keep i a v) = E.fuse keep i (D.s a) (E.twist I M v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c]
  | start j z => rw [E.fuse_root,map_zsmul,E.twist_gate,E.twist_root,E.fuse_root,D.even]
  | cons j k u _ => rw [E.fuse_prepend,E.twist_prepend,E.twist_prepend,E.fuse_prepend,map_mul]

lemma twist_inner (v : Chain I K M) : E.twist I M (E.inner keep v) =
    E.inner keep (E.twist I M v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c]
  | start i z => rw [E.twist_root,E.inner_root,map_zero]
  | cons i k u ih =>
    rw [E.inner_prepend,map_sub,map_neg,E.twist_fuse,E.twist_prepend,ih,
      E.twist_prepend,E.inner_prepend]

lemma arrows_fuse (i : I) (a : A) (v : Chain I K M) :
    E.arrows I M (E.fuse keep i a v) =
      E.fuse keep i (D.d a) (E.twist I M v) + E.fuse keep i a (E.arrows I M v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c];rw [add_add_add_comm]
  | start j z =>
    rw [E.fuse_root,map_zsmul,E.arrows_gate,E.twist_root,E.fuse_root,D.kills,E.arrows_root,
      smul_zero,zero_smul,map_zero,zero_add]
  | cons j k u _ =>
    rw [E.fuse_prepend,E.arrows_prepend,E.twist_prepend,E.arrows_prepend,map_add,
      E.fuse_prepend,E.fuse_prepend,E.fuse_prepend,D.Leibniz,map_add,AddMonoidHom.add_apply]
    abel

lemma arrows_inner (v : Chain I K M) :
    E.arrows I M (E.inner keep v) = E.inner keep (E.arrows I M v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c]
  | start i z => rw [E.arrows_root,E.inner_root,map_zero,map_zero]
  | cons i k u ih =>
    rw [E.inner_prepend,map_sub,map_neg,E.arrows_fuse,E.arrows_prepend,E.arrows_prepend,
      map_add (E.inner keep),E.inner_prepend,E.inner_prepend,E.twist_inner,ih]
    abel

lemma tensor_horiz (v : Chain I K M) :
    E.tensor W I (E.horiz W keep v) = E.horiz W keep (E.tensor W I v) := by
  rw [horiz,AddMonoidHom.add_apply,map_add,AddMonoidHom.add_apply,E.first_tensor]
  congr 1
  rw [E.tensor_eq,E.tensor_eq,map_add,E.arrows_inner,← E.inner_post,E.twist_inner]

end HaefligerThurston.Paths.Alphabet
