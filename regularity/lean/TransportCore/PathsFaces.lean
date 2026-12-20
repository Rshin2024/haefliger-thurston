import TransportCore.PathsWindow

/-!
# The two directions in the path complex

We split the differential into the alternating simplicial sum H
and the internal tensor differential B with its length sign.
All identities here hold on arbitrary coefficients, including
inhomogeneous arrows in intermediate calculations.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp

variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ}

lemma post_comp (f g : M →+ M) (x : Chain I K M) :
    post I K f (post I K g x) = post I K (f.comp g) x := by
  ext p;rw [post_apply,post_apply,post_apply];rfl

lemma post_unit (W : Left L M) (x : Chain I K M) :
    post I K (W.act 1) x = x := by
  ext p;rw [post_apply,W.unit]

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

/-- The nonsource part of the horizontal differential, including signs. -/
def inner : Chain I K M →+ Chain I K M :=
  E.fold 0 (fun i => -E.fuse keep i) (fun i => -E.prepend i)

def horiz : Chain I K M →+ Chain I K M := E.first W I + E.inner keep

def twist (I M : Type) [AddCommGroup M] : Chain I K M →+ Chain I K M :=
  E.fold (root K) 0 (fun i => (E.prepend i).comp D.s.toAddMonoidHom)

def lengthSign (I M : Type) [AddCommGroup M] : Chain I K M →+ Chain I K M :=
  E.fold (root K) 0 (fun i => -E.prepend i)

def arrows (I M : Type) [AddCommGroup M] : Chain I K M →+ Chain I K M :=
  E.fold 0
    (fun i => (before (E.twist I M)).comp ((E.prepend i).comp D.d)) E.prepend

def tensor (I : Type) : Chain I K M →+ Chain I K M :=
  E.arrows I M + (E.twist I M).comp (post I K W.d)

lemma tensor_eq (v : Chain I K M) : E.tensor W I v =
    E.arrows I M v + E.twist I M (post I K W.d v) := rfl

lemma inner_root (i : I) (z : M) : E.inner keep (root K i z) = 0 := by
  rw [inner,E.fold_root];rfl

lemma inner_prepend (i : I) (a : A) (v : Chain I K M) :
    E.inner keep (E.prepend i a v) =
      - E.fuse keep i a v - E.prepend i a (E.inner keep v) := by
  rw [inner,E.fold_prepend,sub_eq_add_neg];rfl

lemma horiz_root (i : I) (z : M) : E.horiz W keep (root K i z) = 0 := by
  rw [horiz,AddMonoidHom.add_apply,E.first_root,E.inner_root,add_zero]

lemma twist_root (i : I) (z : M) : E.twist I M (root K i z) = root K i z := by
  rw [twist,E.fold_root]

lemma twist_prepend (i : I) (a : A) (v : Chain I K M) :
    E.twist I M (E.prepend i a v) = E.prepend i (D.s a) (E.twist I M v) := by
  rw [twist,E.fold_prepend];exact zero_add _

lemma lengthSign_root (i : I) (z : M) :
    E.lengthSign I M (root K i z) = root K i z := by rw [lengthSign,E.fold_root]

lemma lengthSign_prepend (i : I) (a : A) (v : Chain I K M) :
    E.lengthSign I M (E.prepend i a v) = - E.prepend i a (E.lengthSign I M v) := by
  rw [lengthSign,E.fold_prepend];exact zero_add _

lemma arrows_root (i : I) (z : M) :
    E.arrows I M (root K i z) = 0 := by rw [arrows,E.fold_root];rfl

lemma arrows_prepend (i : I) (a : A) (v : Chain I K M) :
    E.arrows I M (E.prepend i a v) =
      E.prepend i (D.d a) (E.twist I M v) + E.prepend i a (E.arrows I M v) := by
  rw [arrows,E.fold_prepend];rfl

lemma parity_eq (v : Chain I K M) :
    E.lengthSign I M (E.twist I M v) = E.parity I M v := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,map_add,a,b]
  | start i z => rw [E.twist_root,E.lengthSign_root,E.parity_root]
  | cons i k v ih => rw [E.twist_prepend,E.lengthSign_prepend,E.parity_prepend,ih]

lemma rest_eq (v : Chain I K M) :
    E.rest keep v = E.inner keep v + E.lengthSign I M (E.arrows I M v) := by
  induction v using E.induction with
  | zero => simp
  | add _ _ a b =>
    simp only [map_add,a,b];rw [add_add_add_comm]
  | start i z => rw [E.rest_root,E.inner_root,E.arrows_root,map_zero,zero_add]
  | cons i k v ih =>
    rw [E.rest_prepend,E.inner_prepend,E.arrows_prepend,
      map_add,E.lengthSign_prepend,E.lengthSign_prepend,E.parity_eq,ih,map_add]
    abel

lemma internal_eq (v : Chain I K M) :
    E.rest keep v + E.parity I M (post I K W.d v) =
      E.inner keep v + E.lengthSign I M (E.tensor W I v) := by
  rw [E.rest_eq,E.tensor_eq,map_add,E.parity_eq,add_assoc]

lemma boundary_eq (v : Chain I K M) :
    E.boundary W keep v = E.horiz W keep v + E.lengthSign I M (E.tensor W I v) := by
  rw [boundary,horiz,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.add_apply,add_assoc,E.internal_eq,← add_assoc]

end Alphabet
end FiniteOrderTools.Paths
