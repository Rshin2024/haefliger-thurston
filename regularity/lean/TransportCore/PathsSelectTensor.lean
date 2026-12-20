import TransportCore.PathsSelect

/-! Internal tensor compatibility, including skipped arrows of positive degree. -/

noncomputable section
namespace FiniteOrderTools.Paths.Alphabet
open Wall Refinement Finsupp
open scoped Classical

variable {I J K M V A : Type} [AddCommGroup M] [AddCommGroup V] [Ring A]
  {D : DGA A} {L : Shape D} (E : Alphabet L K) (W : Left L M)
  (π : J → I) (keep : J → Prop)

lemma twist_gate (j : J) (z : M) :
    E.twist J M (gate K keep j z) = gate K keep j z := by
  unfold gate;split
  · rw [E.twist_root]
  · simp

lemma arrows_gate (j : J) (z : M) : E.arrows J M (gate K keep j z) = 0 := by
  unfold gate;split
  · rw [E.arrows_root]
  · simp

lemma via_twist (ys : List J) (j : J) (a : A) (u : Chain I K M) :
    E.twist J M (E.via π keep j ys a u) = E.via π keep j ys (D.s a) (E.twist I M u) := by
  induction ys generalizing j a u with
  | nil =>
    induction u using E.induction generalizing a with
    | zero => simp
    | add _ _ b c => simp only [map_add,b,c]
    | start i z => rw [E.twist_root,E.via_nil_root,E.via_nil_root,map_zsmul,E.twist_gate,D.even]
    | cons i k v ih => rw [E.twist_prepend,E.via_nil_prepend,E.via_nil_prepend,ih,map_mul]
  | cons y ys ih =>
    induction u using E.induction generalizing a with
    | zero => simp
    | add _ _ b c => simp only [map_add,b,c]
    | start i z =>
      by_cases e : π y = i
      · subst i
        rw [E.via_hit_root,E.twist_root,E.via_hit_root,E.twist_prepend,ih,map_one,E.twist_root]
      rw [E.twist_root,E.via_miss_root π keep e,E.via_miss_root π keep e,
        map_zsmul,E.twist_gate,D.even]
    | cons i k v rec =>
      by_cases e : π y = i
      · subst i
        rw [E.via_hit_prepend,E.twist_prepend,ih,map_one,E.twist_prepend,E.via_hit_prepend]
      rw [E.twist_prepend,E.via_miss_prepend π keep e,E.via_miss_prepend π keep e,rec,map_mul]

lemma via_post (ys : List J) (j : J) (a : A) (f : M →+ V) (u : Chain I K M) :
    E.via π keep j ys a (post I K f u) = post J K f (E.via π keep j ys a u) := by
  induction ys generalizing j a u with
  | nil =>
    induction u using E.induction generalizing a with
    | zero => simp
    | add _ _ b c => simp only [map_add,b,c]
    | start i z => rw [post_root,E.via_nil_root,E.via_nil_root,map_zsmul,post_gate]
    | cons i k v ih => rw [post_prepend,E.via_nil_prepend,E.via_nil_prepend,ih]
  | cons y ys ih =>
    induction u using E.induction generalizing a with
    | zero => simp
    | add _ _ b c => simp only [map_add,b,c]
    | start i z =>
      by_cases e : π y = i
      · subst i
        rw [E.via_hit_root,post_root,E.via_hit_root,post_prepend,← ih,post_root]
      rw [post_root,E.via_miss_root π keep e,E.via_miss_root π keep e,map_zsmul,post_gate]
    | cons i k v rec =>
      by_cases e : π y = i
      · subst i
        rw [post_prepend,E.via_hit_prepend,E.via_hit_prepend,post_prepend,← ih,post_prepend]
      rw [post_prepend,E.via_miss_prepend π keep e,E.via_miss_prepend π keep e,rec]

lemma via_add (ys : List J) (j : J) (a b : A) (u : Chain I K M) :
    E.via π keep j ys (a+b) u = E.via π keep j ys a u + E.via π keep j ys b u := by
  rw [map_add,AddMonoidHom.add_apply]

lemma via_arrows (ys : List J) (j : J) (a : A) (u : Chain I K M) :
    E.arrows J M (E.via π keep j ys a u) =
      E.via π keep j ys (D.d a) (E.twist I M u) + E.via π keep j ys a (E.arrows I M u) := by
  induction ys generalizing j a u with
  | nil =>
    induction u using E.induction generalizing a with
    | zero => simp
    | add _ _ b c => simp only [map_add,b,c];rw [add_add_add_comm]
    | start i z =>
      rw [E.arrows_root,E.twist_root,E.via_nil_root,E.via_nil_root,map_zsmul,E.arrows_gate,D.kills,
        map_zero,smul_zero,zero_smul,zero_add]
    | cons i k v ih =>
      rw [E.twist_prepend,E.arrows_prepend,map_add,E.via_nil_prepend,E.via_nil_prepend,
        E.via_nil_prepend,E.via_nil_prepend,ih,D.Leibniz,E.via_add];abel
  | cons y ys ih =>
    induction u using E.induction generalizing a with
    | zero => simp
    | add _ _ b c => simp only [map_add,b,c];rw [add_add_add_comm]
    | start i z =>
      by_cases e : π y = i
      · subst i
        rw [E.via_hit_root,E.arrows_prepend,ih,D.d_one,map_zero,AddMonoidHom.zero_apply,zero_add,
          E.twist_root,E.arrows_root,E.via_hit_root,E.via_twist,E.twist_root,map_one,
          map_zero,map_zero,map_zero]
      rw [E.arrows_root,E.twist_root,E.via_miss_root π keep e,E.via_miss_root π keep e,
        map_zsmul,E.arrows_gate,D.kills,map_zero,smul_zero,zero_smul,zero_add]
    | cons i k v rec =>
      by_cases e : π y = i
      · subst i
        rw [E.via_hit_prepend,E.arrows_prepend,E.via_twist,ih,D.d_one,map_one,map_zero,
          AddMonoidHom.zero_apply,zero_add,E.twist_prepend,E.arrows_prepend]
        simp only [map_add,E.via_hit_prepend]
      rw [E.twist_prepend,E.arrows_prepend,map_add,E.via_miss_prepend π keep e,
        E.via_miss_prepend π keep e,E.via_miss_prepend π keep e,E.via_miss_prepend π keep e,
        rec,D.Leibniz,E.via_add];abel

theorem via_tensor (ys : List J) (j : J) (u : Chain I K M) :
    E.tensor W J (E.via π keep j ys 1 u) = E.via π keep j ys 1 (E.tensor W I u) := by
  rw [E.tensor_eq,E.tensor_eq,E.via_arrows,D.d_one,map_zero,AddMonoidHom.zero_apply,
    zero_add,← E.via_post,E.via_twist,map_one D.s,map_add]

end FiniteOrderTools.Paths.Alphabet
