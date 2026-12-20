import PathsDouble

/-!
# Face support on the admissible path subgroup

A horizontal label can only lose vertices. Even after arbitrary
face operations its owner list is a sublist of the old one and its
endpoint is visible.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Finsupp
open scoped Classical

variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {keep : I → Prop} {p q : Key I K} {xs : List I}

lemma last_eq (e : vertices p = vertices q) : last p = last q := by
  obtain ⟨i,l⟩ := p
  obtain ⟨j,r⟩ := q
  obtain ⟨a,b⟩ := List.cons.inj e
  unfold last; rw [a,b]

def inside (K M : Type) [AddCommGroup M] (keep : I → Prop) (xs : List I) :=
  held M (fun p : Key I K => (vertices p).Sublist xs ∧ keep (last p))

lemma inside_of_line {u : Chain I K M} (l : u ∈ line K M (vertices p)) (e : keep (last p))
    (s : (vertices p).Sublist xs) : u ∈ inside K M keep xs := by
  intro q hq
  have b := l q hq
  exact ⟨by rw [b];exact s,by rw [last_eq b];exact e⟩

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M)

lemma prepend_inside {u : Chain I K M} (e : u ∈ inside K M keep xs) (i : I) (a : A) :
    E.prepend i a u ∈ inside K M keep (i::xs) := by
  apply E.prepend_mem
  intro k _ p hp
  exact held_single (P:=fun q : Key I K => (vertices q).Sublist (i::xs) ∧ keep (last q))
    ⟨by rw [vertices_step]; exact (e _ hp).1.cons_cons _,by rw [last_step]; exact (e _ hp).2⟩ _

lemma fuse_inside (e : keep (last p)) (i : I) (a : A) (z : M) :
    E.fuse keep i a (single p z) ∈ inside K M keep (i::vertices p) := by
  obtain ⟨j,_|⟨⟨k,r⟩,l⟩⟩ := p
  · change E.fuse keep i a (root K j z) ∈ _
    rw [E.fuse_root]
    apply AddSubgroup.zsmul_mem
    unfold gate;split
    · exact inside_of_line (p:=(i,[])) (root_line _ _ _) (by exact ‹keep i›)
        ((List.nil_sublist _).cons_cons _)
    · rw [AddMonoidHom.zero_apply]; exact AddSubgroup.zero_mem _
  · let q : Key I K := (r,l)
    change E.fuse keep i a (single (step j k q) z) ∈ inside _ _ _ (i::j::vertices q)
    change keep (last (step j k q)) at e
    rw [last_step] at e
    rw [← E.prepend_single,E.fuse_prepend]
    apply E.prepend_inside
    exact inside_of_line (line_single _ _) e (List.sublist_cons_self _ _)

lemma inner_inside (e : keep (last p)) (z : M) :
    E.inner keep (single p z) ∈ inside K M keep (vertices p) := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil =>
    change E.inner keep (root K i z) ∈ _
    rw [E.inner_root];exact AddSubgroup.zero_mem _
  | cons t l ih =>
    obtain ⟨k,j⟩ := t
    let q : Key I K := (j,l)
    change keep (last (step i k q)) at e
    rw [last_step] at e
    change E.inner keep (single (step i k q) z) ∈ inside _ _ _ (i::vertices q)
    rw [← E.prepend_single,E.inner_prepend]
    exact AddSubgroup.sub_mem _ (AddSubgroup.neg_mem _ (E.fuse_inside e i _ _))
      (E.prepend_inside (ih j e) _ _)

lemma first_inside (e : keep (last p)) (z : M) :
    E.first W I (single p z) ∈ inside K M keep (vertices p) := by
  obtain ⟨i,_|⟨⟨k,j⟩,l⟩⟩ := p
  · change E.first W I (root K i z) ∈ _
    rw [E.first_root];exact AddSubgroup.zero_mem _
  · let q : Key I K := (j,l)
    change keep (last (step i k q)) at e
    rw [last_step] at e
    change E.first W I (single (step i k q) z) ∈ inside _ _ _ (i::vertices q)
    rw [← E.prepend_single,E.first_prepend,post_single]
    exact inside_of_line (line_single _ _) e (List.sublist_cons_self _ _)

lemma boundary_inside (e : keep (last p)) (z : M) :
    E.boundary W keep (single p z) ∈ inside K M keep (vertices p) := by
  rw [E.boundary_eq,horiz,AddMonoidHom.add_apply,E.lengthSign_line (E.tensor_single W p z)]
  exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (E.first_inside W e z) (E.inner_inside e z))
    (sign_mem _ (inside_of_line (E.tensor_single W _ _) e (List.Sublist.refl _)))

theorem boundary_legal {u : Chain I K M} (e : u ∈ legal K M keep) :
    E.boundary W keep u ∈ legal K M keep := by
  apply each_mem
  intro p hp q hq
  obtain ⟨sub,w⟩ := E.boundary_inside W (e _ hp).2 _ q hq
  exact ⟨(e _ hp).1.sublist sub,w⟩

end Alphabet
end HaefligerThurston.Paths
