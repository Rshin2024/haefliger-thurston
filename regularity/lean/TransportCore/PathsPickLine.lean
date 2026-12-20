import TransportCore.PathsPickFaces

/-! Exact object lists after selection and the identity selection. -/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp
open scoped Classical

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {π : J → I} {xs : List I}
  {ys : List J} {p : Key I K}

def last : Key I K → I := fun p => (p.2.map Prod.snd).getLastD p.1

lemma last_step (i : I) (k : K) (p : Key I K) : last (step i k p) = last p := by
  change (p.1::p.2.map Prod.snd).getLastD i = _
  rw [List.getLastD_cons];rfl

lemma Alphabet.Trace.terminal {E : Alphabet L K} {X : Matrix L h} (t : E.Trace X p) :
    h (last p) = 0 := by
  induction t with
  | start e => exact e
  | next _ _ _ ih => rw [last_step,ih]

lemma Strict.missing {i : I} (s : Strict h (i::xs)) {ts : List I} (e : ts.Sublist xs) :
    ∀ v ∈ ts, id v ≠ i := by
  intro v u w
  have m := s.next v (e.subset u)
  change v=i at w
  subst v;omega

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M) (keep : J → Prop)

lemma first_line {i : I} {u : Chain I K M}
    (e : u ∈ line K M (i::xs)) : E.first W I u ∈ line K M xs := by
  apply each_mem
  rintro ⟨j,_|⟨⟨k,r⟩,l⟩⟩ hp
  · have a : E.first W I (single (j,[]) (u (j,[]))) = 0 := E.first_root _ _ _
    rw [a];exact AddSubgroup.zero_mem _
  · have a : vertices (r,l) = xs := (List.cons.inj (e _ hp)).2
    have b := E.first_prepend W j (E.atom k) (single (r,l) (u (j,(k,r)::l)))
    rw [E.prepend_single] at b
    simp only [step] at b
    rw [b,← a];exact post_line _ (line_single _ _)

lemma via_line_nil (π : J → I) (j : J) (a : A) (u : Chain I K M) :
    E.via π keep j [] a u ∈ line K M [j] := by
  induction u using E.induction generalizing a with
  | zero => rw [map_zero];exact AddSubgroup.zero_mem _
  | add _ _ x y => rw [map_add];exact AddSubgroup.add_mem _ (x _) (y _)
  | start i z => rw [E.via_nil_root];exact AddSubgroup.zsmul_mem _ (gate_line _ _ _ _) _
  | cons i k u ih => rw [E.via_nil_prepend];exact ih _

lemma via_line (s : Strict h (vertices p)) (e : Align h π (vertices p) ys)
    (j : J) (a : A) (z : M) : E.via π keep j ys a (single p z) ∈ line K M (j::ys) := by
  induction ys generalizing p j a with
  | nil => exact E.via_line_nil _ _ _ _ _
  | cons y ys ih =>
    obtain ⟨i,l⟩ := p
    induction l generalizing i a with
    | nil =>
      have w : π y = (i,([] : List (K × I))).1 := List.mem_singleton.mp e.head
      rw [E.via_hit π keep w]
      exact E.prepend_line _ _ (ih s e.tail _ _)
    | cons u l rec =>
      obtain ⟨k,r⟩ := u
      by_cases w : π y = i
      · have eq : π y = (i,(k,r)::l).1 := w
        rw [E.via_hit π keep eq]; exact E.prepend_line _ _ (ih s e.tail _ _)
      change Strict h (i::vertices (r,l)) at s
      change Align h π (i::vertices (r,l)) (y::ys) at e
      have b := e.none s w
      have step_eq : single (i,(k,r)::l) z = E.prepend i (E.atom k) (single (r,l) z) :=
        (E.prepend_single i k (r,l) z).symm
      rw [step_eq,E.via_skip π keep b]
      exact rec _ _ s.tail (e.drop b)

lemma pick_line (s : Strict h (vertices p)) (e : Align h π (vertices p) ys) (z : M) :
    E.pick W π keep ys (single p z) ∈ line K M ys := by
  cases ys with
  | nil => rw [E.pick_nil];exact AddSubgroup.zero_mem _
  | cons y ys =>
    rw [E.pick_eq W π keep y]
    exact E.first_line W (E.via_line keep s e y 1 z)

lemma via_identity {seen : I → Prop} (s : Strict h (vertices p)) (e : seen (last p))
    (z : M) : E.via id seen p.1 (vertices p).tail 1 (single p z) = single p z := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil =>
    change E.via id seen i [] 1 (root K i z) = root K i z
    change seen i at e
    rw [E.via_nil_root,map_one D.e,one_smul,gate,ite_eq_left e]
  | cons u l ih =>
    obtain ⟨k,r⟩ := u
    let v : Key I K := (r,l)
    change E.via id seen i (vertices v) 1 (single (step i k v) z) = single (step i k v) z
    change Strict h (i::vertices v) at s
    change seen (last (step i k v)) at e
    rw [last_step] at e
    rw [← E.prepend_single,E.via_skip id seen (s.missing (List.Sublist.refl _)),mul_one]
    have a := E.via_hit id seen (p:=v) (y:=r) rfl i (vertices v).tail (E.atom k) z
    change E.via id seen i (vertices v) (E.atom k) (single v z) =
      E.prepend i (E.atom k) (E.via id seen v.1 (vertices v).tail 1 (single v z)) at a
    rw [a,ih _ s.tail e]

lemma pick_identity {seen : I → Prop} (s : Strict h (vertices p)) (e : seen (last p))
    (z : M) : E.pick W id seen (vertices p) (single p z) = single p z :=
  (E.pick_hit W id seen (p:=p) (y:=p.1) rfl (vertices p).tail z).trans
    (E.via_identity s e z)

end Alphabet
end FiniteOrderTools.Paths
