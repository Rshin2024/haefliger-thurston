import TransportCore.PathsTensorGrade

/-!
# Degree and support of the subdivided paths

Visibility is tested after selection. In particular a last object
may be dropped even when some earlier objects are invisible.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp Refinement.Tuples Assembly.Prism

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {x y z : ℕ}
  {π : J → I} {keep : I → Prop} {P : Plan I J} {p : Key I K}

def ends (K M : Type) [AddCommGroup M] (keep : I → Prop) : AddSubgroup (Chain I K M) :=
  held M (fun p => keep (last p))

lemma gate_ends (K : Type) (keep : I → Prop) (i : I) (z : M) :
    gate K keep i z ∈ ends K M keep := by
  classical
  unfold gate;split
  · exact held_single (i:=(i,[])) (P:=fun p => keep (last p)) (by exact ‹keep i›) z
  · rw [AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M)

lemma prepend_ends (i : I) (a : A) {u : Chain I K M} (e : u ∈ ends K M keep) :
    E.prepend i a u ∈ ends K M keep := by
  apply E.prepend_mem
  intro k _ p hp
  exact held_single (P:=fun p => keep (last p)) (by rw [last_step];exact e p hp) _

lemma first_ends {u : Chain I K M} (e : u ∈ ends K M keep) : E.first W I u ∈ ends K M keep := by
  apply each_mem
  rintro ⟨i,_|⟨⟨k,j⟩,l⟩⟩ hp
  · change E.first W I (root K i _) ∈ _
    rw [E.first_root];exact AddSubgroup.zero_mem _
  · have u' := e _ hp
    change keep (last (step i k (j,l))) at u'
    rw [last_step] at u'
    change E.first W I (single (step i k (j,l)) _) ∈ _
    rw [← E.prepend_single,E.first_prepend,post_single]
    exact held_single (P:=fun p => keep (last p)) u' _

lemma via_ends (π : J → I) (keep : J → Prop) (j : J) (ys : List J) (a : A)
    (u : Chain I K M) : E.via π keep j ys a u ∈ ends K M keep := by
  induction ys generalizing j a u with
  | nil =>
    induction u using E.induction generalizing a with
    | zero => rw [map_zero];exact AddSubgroup.zero_mem _
    | add _ _ b c => rw [map_add];exact AddSubgroup.add_mem _ (b _) (c _)
    | start i z => rw [E.via_nil_root]; exact AddSubgroup.zsmul_mem _ (gate_ends _ _ _ _) _
    | cons i k u ih => rw [E.via_nil_prepend]; exact ih _
  | cons y ys ih =>
    induction u using E.induction generalizing a with
    | zero => rw [map_zero];exact AddSubgroup.zero_mem _
    | add _ _ b c => rw [map_add];exact AddSubgroup.add_mem _ (b _) (c _)
    | start i z =>
      by_cases e : π y = i
      · subst i
        rw [E.via_hit_root]
        exact E.prepend_ends _ _ (ih _ _ _)
      rw [E.via_miss_root π keep e];exact AddSubgroup.zsmul_mem _ (gate_ends _ _ _ _) _
    | cons i k u rec =>
      by_cases e : π y = i
      · subst i
        rw [E.via_hit_prepend]
        exact E.prepend_ends _ _ (ih _ _ _)
      rw [E.via_miss_prepend π keep e];exact rec _

lemma pick_ends (π : J → I) (keep : J → Prop) (ys : List J) (u : Chain I K M) :
    E.pick W π keep ys u ∈ ends K M keep := by
  cases ys with
  | nil => rw [E.pick_nil]; exact AddSubgroup.zero_mem _
  | cons y ys =>
    rw [E.pick_eq W π keep y]
    exact E.first_ends W (E.via_ends _ _ _ _ _ _)

lemma pick_grade (π : J → I) (keep : J → Prop) {ys : List J}
    (s : Strict h (vertices p)) (e : Align h π (vertices p) ys)
    (l : ys.length = (vertices p).length) {m : M} (hm : m ∈ W.grade y) :
    E.pick W π keep ys (single p m) ∈ W.totalGrade E.wt (E.wt p + y) := by
  have a : E.pick W π keep ys (single p m) ∈ W.totalGrade E.mass (E.mass p+y) := by
    cases ys with
    | nil => rw [E.pick_nil];exact AddSubgroup.zero_mem _
    | cons v ys =>
      rw [E.pick_eq W π keep v]
      apply E.mass_first
      have b := E.mass_via W π keep v (v::ys) L.unit p hm
      rwa [zero_add] at b
  have b := E.mass_lift W (E.pick_line W keep s e m) a
  rw [l,vertices,List.length_cons,List.length_map,Nat.succ_sub_one] at b
  rw [E.wt_mass,add_right_comm];exact b

lemma subdivide_mem (π : J → I) (keep : I → Prop) (P : Plan I J) (p : Key I K) (z : M)
    {S : AddSubgroup (Chain J K M)}
    (e : ∀ ys, P.Occurs (vertices p) ys → E.pick W π (keep ∘ π) ys (single p z) ∈ S) :
    E.subdivide W π keep P (single p z) ∈ S := by
  rw [E.subdivide_single]
  refine map_words (f:=(E.pull W π (keep ∘ π)).flip (single p z)) ?_ (P.support (vertices p))
  intro ys h
  change E.pull W π _ (word ys) (single p z) ∈ S
  rw [E.pull_word];exact e _ h

lemma subdivide_grade (keep : I → Prop) (s : Strict h (vertices p))
    (c : Covers h π P (vertices p)) {m : M} (hm : m ∈ W.grade y) :
    E.subdivide W π keep P (single p m) ∈ W.totalGrade E.wt (E.wt p+y) := by
  apply E.subdivide_mem
  intro ys b
  exact E.pick_grade W _ _ s (c _ (List.Sublist.refl _) _ b) b.length hm

lemma subdivide_support (keep : I → Prop) (s : Strict h (vertices p))
    (c : Covers h π P (vertices p)) (m : M) :
    E.subdivide W π keep P (single p m) ∈ held M (fun q =>
      P.Occurs (vertices p) (vertices q) ∧ keep (π (last q))) := by
  apply E.subdivide_mem
  intro ys b q hq
  have l := E.pick_line W (keep ∘ π) s (c _ (List.Sublist.refl _) _ b) m q hq
  exact ⟨l.symm ▸ b,E.pick_ends W _ _ _ _ q hq⟩

end Alphabet
end FiniteOrderTools.Paths
