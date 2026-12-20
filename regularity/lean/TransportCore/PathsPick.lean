import TransportCore.PathsOrder

/-!
# Selection at the actual source

Deleting the pending source applies the entire omitted prefix to
the coefficient. The pending source name and its visibility disappear.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Alphabet
open Wall Refinement Finsupp
open scoped Classical

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} (E : Alphabet L K) (W : Left L M)
  (π : J → I) (keep : J → Prop)

lemma fuse_gate {j k : J} (e : keep j → keep k) (a : A) (z : M) :
    E.fuse keep j a (gate K keep k z) = D.e a • gate K keep j z := by
  by_cases h : keep k
  · rw [gate,ite_eq_left h,E.fuse_root]
  simp [gate,h,mt e h]

lemma fuse_stopped {j k : J} (e : keep j → keep k) (a b : A) (z : M) :
    E.fuse keep j a (D.e b • gate K keep k z) = D.e (b*a) • gate K keep j z := by
  rw [map_zsmul,E.fuse_gate keep e,map_mul,mul_smul]

lemma fuse_via {j k : J} (e : keep j → keep k) (ys : List J) (a b : A) (u : Chain I K M) :
    E.fuse keep j a (E.via π keep k ys b u) = E.via π keep j ys (b*a) u := by
  induction u using E.induction generalizing b with
  | zero => simp
  | add _ _ c d => simp only [map_add,c,d]
  | start i z =>
    cases ys with
    | nil => rw [E.via_nil_root,E.via_nil_root,E.fuse_stopped keep e]
    | cons y ys =>
      by_cases w : π y = i
      · subst i;rw [E.via_hit_root,E.via_hit_root,E.fuse_prepend]
      rw [E.via_miss_root π keep w,E.via_miss_root π keep w,E.fuse_stopped keep e]
  | cons i l u ih =>
    cases ys with
    | nil => rw [E.via_nil_prepend,E.via_nil_prepend,ih,mul_assoc]
    | cons y ys =>
      by_cases w : π y = i
      · subst i;rw [E.via_hit_prepend,E.via_hit_prepend,E.fuse_prepend]
      rw [E.via_miss_prepend π keep w,E.via_miss_prepend π keep w,ih,mul_assoc]

lemma first_via_nil (j : J) (a : A) (u : Chain I K M) :
    E.first W J (E.via π keep j [] a u) = 0 := by
  induction u using E.induction generalizing a with
  | zero => simp
  | add _ _ c d => simp only [map_add,c,d,zero_add]
  | start i z => rw [E.via_nil_root,map_zsmul,E.first_gate,smul_zero]
  | cons i l u ih => rw [E.via_nil_prepend,ih]

lemma source_independent (j k : J) (ys : List J) (b a : A) (u : Chain I K M) :
    E.first W J (E.via π keep j ys b (post I K (W.act a) u)) =
      E.first W J (E.via π keep k ys (b*a) u) := by
  cases ys with
  | nil => rw [E.first_via_nil,E.first_via_nil]
  | cons y ys =>
    induction u using E.induction generalizing b with
    | zero => simp
    | add _ _ c d => simp only [map_add,c,d]
    | start i z =>
      by_cases w : π y = i
      · subst i
        rw [post_root,E.via_hit_root,E.via_hit_root,E.first_prepend,E.first_prepend,
          ← post_root, E.via_post,post_action]
      rw [post_root,E.via_miss_root π keep w,E.via_miss_root π keep w,
        map_zsmul,map_zsmul,E.first_gate,E.first_gate,smul_zero,smul_zero]
    | cons i l u ih =>
      by_cases w : π y = i
      · subst i
        rw [post_prepend,E.via_hit_prepend,E.via_hit_prepend,E.first_prepend,E.first_prepend,
          ← post_prepend,E.via_post,post_action]
      rw [post_prepend,E.via_miss_prepend π keep w,E.via_miss_prepend π keep w,ih,mul_assoc]

def pick : List J → Chain I K M →+ Chain J K M
  | [] => 0
  | y::ys => (E.first W J).comp (E.via π keep y (y::ys) 1)

lemma pick_nil (u : Chain I K M) : E.pick W π keep [] u = 0 := rfl

lemma pick_post (j : J) (ys : List J) (a : A) (u : Chain I K M) :
    E.pick W π keep ys (post I K (W.act a) u) = E.first W J (E.via π keep j ys a u) := by
  cases ys with
  | nil => rw [E.pick_nil,E.first_via_nil]
  | cons y ys =>
    rw [pick,AddMonoidHom.comp_apply,E.source_independent W π keep y j,one_mul]

lemma pick_eq (j : J) (ys : List J) (u : Chain I K M) :
    E.pick W π keep ys u = E.first W J (E.via π keep j ys 1 u) := by
  have e := E.pick_post W π keep j ys 1 u
  rwa [post_unit] at e

lemma pick_hit {p : Key I K} {y : J} (e : π y = p.1) (ys : List J) (z : M) :
    E.pick W π keep (y::ys) (single p z) = E.via π keep y ys 1 (single p z) := by
  rw [E.pick_eq W π keep y,E.via_hit π keep e,E.first_prepend,post_unit]

lemma pick_hit_line {xs : List I} {y : J} (ys : List J) {u : Chain I K M}
    (e : u ∈ line K M (π y::xs)) :
    E.pick W π keep (y::ys) u = E.via π keep y ys 1 u := by
  rw [E.pick_eq W π keep y,E.via_hit_line π keep _ _ _ e,E.first_prepend,post_unit]

lemma pick_skip {i : I} {ys : List J} (h : ∀ y ∈ ys, π y ≠ i) (b : A) (u : Chain I K M) :
    E.pick W π keep ys (E.prepend i b u) = E.pick W π keep ys (post I K (W.act b) u) := by
  cases ys with
  | nil => rw [E.pick_nil,E.pick_nil]
  | cons y ys =>
    rw [E.pick_eq W π keep y,E.via_skip π keep h,mul_one,E.pick_post W π keep y]

lemma pick_tensor (ys : List J) (u : Chain I K M) :
    E.tensor W J (E.pick W π keep ys u) = E.pick W π keep ys (E.tensor W I u) := by
  cases ys with
  | nil => rw [E.pick_nil,E.pick_nil,map_zero]
  | cons y ys =>
    rw [E.pick_eq W π keep y,E.pick_eq W π keep y,← E.first_tensor,E.via_tensor]

end FiniteOrderTools.Paths.Alphabet
