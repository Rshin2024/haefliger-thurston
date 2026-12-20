import PathsLift

/-!
# Square of the horizontal differential on all visible paths

Only the endpoint action requires any restriction on the object
list. We allow arbitrary repetitions, and do not require strict
old paths after subdivision.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Finsupp
open scoped Classical

variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {p : Key I K} {i j : I} {keep : I → Prop}

def legal (K M : Type) [AddCommGroup M] (keep : I → Prop) :=
  held M (fun p : Key I K => Safe keep (vertices p) ∧ keep (last p))

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M)

lemma fuse_fuse (e : keep i → keep j) (a b : A) (u : Chain I K M) :
    E.fuse keep i a (E.fuse keep j b u) = E.fuse keep i (b*a) u := by
  induction u using E.induction with
  | zero => simp
  | add _ _ c d => simp only [map_add,c,d]
  | start k z => rw [E.fuse_root,E.fuse_root,E.fuse_stopped keep e]
  | cons k l u _ => rw [E.fuse_prepend,E.fuse_prepend,E.fuse_prepend,mul_assoc]

lemma inner_fuse (e : keep i → keep p.1) (a : A) (z : M) :
    E.inner keep (E.fuse keep i a (single p z)) =
      E.fuse keep i a (E.inner keep (single p z)) := by
  obtain ⟨j,_|⟨⟨k,r⟩,l⟩⟩ := p
  · change E.inner keep (E.fuse keep i a (root K j z)) =
      E.fuse keep i a (E.inner keep (root K j z))
    rw [E.fuse_root,map_zsmul,E.inner_gate,smul_zero,E.inner_root,map_zero]
  · change keep i → keep j at e
    change E.inner keep (E.fuse keep i a (single (step j k (r,l)) z)) =
      E.fuse keep i a (E.inner keep (single (step j k (r,l)) z))
    rw [← E.prepend_single,E.fuse_prepend,E.inner_prepend,E.inner_prepend,
      map_sub,map_neg,E.fuse_fuse e,E.fuse_prepend]

lemma inner_sq (s : Safe keep (vertices p)) (z : M) :
    E.inner keep (E.inner keep (single p z)) = 0 := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil =>
    change E.inner keep (E.inner keep (root K i z)) = 0
    rw [E.inner_root,map_zero]
  | cons t l ih =>
    obtain ⟨k,j⟩ := t
    let q : Key I K := (j,l)
    change Safe keep (i::vertices q) at s
    have e : keep i → keep q.1 := s.next q.1 List.mem_cons_self
    change E.inner keep (E.inner keep (single (step i k q) z)) = 0
    rw [← E.prepend_single,E.inner_prepend,map_sub,map_neg,E.inner_fuse e,
      E.inner_prepend,ih j s.tail,map_zero,sub_zero,sub_self]

lemma horiz_sq_one (s : Safe keep (vertices p)) (z : M) :
    E.horiz W keep (E.horiz W keep (single p z)) = 0 := by
  have u : E.horiz W keep (single p z) =
      E.first W I (single p z) + E.inner keep (single p z) := rfl
  rw [u,map_add]
  have b : E.horiz W keep (E.inner keep (single p z)) =
      E.first W I (E.inner keep (single p z)) + E.inner keep (E.inner keep (single p z)) := rfl
  rw [b,E.first_inner,E.inner_sq s,add_zero,add_neg_cancel]

lemma horiz_sq {u : Chain I K M} (e : u ∈ legal K M keep) :
    E.horiz W keep (E.horiz W keep u) = 0 := by
  apply each_eq ((E.horiz W keep).comp (E.horiz W keep)) 0
  intro p hp;exact E.horiz_sq_one W (e p hp).1 _

end Alphabet
end HaefligerThurston.Paths
