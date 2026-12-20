import TransportCore.PathsWords

/-!
# The source-first two-sided bar differential

For a path starting with an arrow a, deleting the source applies a
to the final coefficient slot. Deleting the next vertex composes
the first two arrows, or uses augmentation if only one remains.
The parity operator includes both arrow degrees and path length.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp
open scoped Classical

variable {I K M A : Type} [AddCommGroup M] [Ring A] {D : DGA A} {L : Shape D}

def gate (K : Type) (keep : I → Prop) (i : I) : M →+ Chain I K M :=
  if keep i then root K i else 0

def after {B V : Type} [AddCommGroup B] [AddCommGroup V] (u : V →+ B) :
    (M →+ V) →+ (M →+ B) where
  toFun f := u.comp f
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def before {B V : Type} [AddCommGroup B] [AddCommGroup V] (u : M →+ V) :
    (V →+ B) →+ (M →+ B) where
  toFun f := f.comp u
  map_zero' := rfl
  map_add' _ _ := rfl

def through (I K : Type) : (M →+ M) →+ (Chain I K M →+ Chain I K M) where
  toFun := post I K
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    apply each_eq
    intro p _
    rw [post_single,AddMonoidHom.zero_apply,single_zero,AddMonoidHom.zero_apply]
  map_add' := by
    intro f g
    apply AddMonoidHom.ext
    intro v
    apply each_eq
    intro p _
    rw [post_single,AddMonoidHom.add_apply,AddMonoidHom.add_apply,post_single,post_single,single_add]

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

def fuseAt (i : I) (a : A) : Key I K → M →+ Chain I K M
  | (_,[]) => D.e a • gate K keep i
  | (_,(k,j)::l) => (E.prepend i (E.atom k*a)).comp (singleAddHom (j,l))

def fuse (i : I) : A →+ Chain I K M →+ Chain I K M where
  toFun a := liftAddHom (E.fuseAt keep i a)
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    apply each_eq
    rintro ⟨j,_|⟨⟨k,r⟩,l⟩⟩ _
    · rw [liftAddHom_apply_single,fuseAt,map_zero,AddMonoidHom.smul_apply,zero_smul,
        AddMonoidHom.zero_apply]
    · rw [liftAddHom_apply_single,fuseAt,mul_zero,map_zero,AddMonoidHom.comp_apply,
        AddMonoidHom.zero_apply,AddMonoidHom.zero_apply]
  map_add' := by
    intro a b
    apply AddMonoidHom.ext
    intro v
    apply each_eq
    rintro ⟨j,_|⟨⟨k,r⟩,l⟩⟩ _
    · simp only [liftAddHom_apply_single,fuseAt,map_add,AddMonoidHom.smul_apply,add_smul,AddMonoidHom.add_apply]
    · simp only [liftAddHom_apply_single,fuseAt,mul_add,map_add,AddMonoidHom.add_apply,
        AddMonoidHom.comp_apply]

lemma fuse_root (i j : I) (a : A) (z : M) :
    E.fuse keep i a (root K j z) = D.e a • gate K keep i z := by
  change liftAddHom (E.fuseAt keep i a) (single (j,[]) z) = _
  rw [liftAddHom_apply_single,fuseAt,AddMonoidHom.smul_apply]

lemma fuse_prepend (i j : I) (a b : A) (v : Chain I K M) :
    E.fuse keep i a (E.prepend j b v) = E.prepend i (b*a) v := by
  let l := (E.fuse keep i a).comp ((AddMonoidHom.eval v).comp (E.prepend j))
  let r := ((AddMonoidHom.eval v).comp (E.prepend i)).comp (AddMonoidHom.mulRight a)
  have he : l = r := by
    apply E.ext
    intro k
    refine each_eq (v:=v) ((E.fuse keep i a).comp (E.prepend j (E.atom k)))
      (E.prepend i (E.atom k*a)) ?_
    rintro ⟨o,u⟩ _
    rw [AddMonoidHom.comp_apply,E.prepend_single]
    change liftAddHom (E.fuseAt (M:=M) keep i a) (single (step j k (o,u)) _) = _
    rw [liftAddHom_apply_single];rfl
  exact DFunLike.congr_fun he b

def first (I : Type) : Chain I K M →+ Chain I K M :=
  E.fold 0 (fun _ => (through I K).comp W.act) 0

def parity (I M : Type) [AddCommGroup M] : Chain I K M →+ Chain I K M :=
  E.fold (root K) 0 (fun i => -((E.prepend i).comp D.s.toAddMonoidHom))

def rest : Chain I K M →+ Chain I K M :=
  E.fold 0 (fun i => -E.fuse keep i - (before (E.parity I M)).comp ((E.prepend i).comp D.d))
    (fun i => -E.prepend i)

def boundary : Chain I K M →+ Chain I K M :=
  E.first W I + E.rest keep + (E.parity I M).comp (post I K W.d)

lemma first_root (i : I) (z : M) : E.first W I (root K i z) = 0 := by
  rw [first,E.fold_root];rfl

lemma first_prepend (i : I) (a : A) (v : Chain I K M) :
    E.first W I (E.prepend i a v) = post I K (W.act a) v := by
  rw [first,E.fold_prepend]
  exact add_zero _

lemma parity_root (i : I) (z : M) : E.parity I M (root K i z) = root K i z := by
  rw [parity,E.fold_root]

lemma parity_prepend (i : I) (a : A) (v : Chain I K M) :
    E.parity I M (E.prepend i a v) = - E.prepend i (D.s a) (E.parity I M v) := by
  rw [parity,E.fold_prepend]
  exact zero_add _

lemma rest_root (i : I) (z : M) : E.rest keep (root K i z) = 0 := by
  rw [rest,E.fold_root];rfl

lemma rest_prepend (i : I) (a : A) (v : Chain I K M) :
    E.rest keep (E.prepend i a v) =
      - E.fuse keep i a v - E.prepend i (D.d a) (E.parity I M v) -
        E.prepend i a (E.rest keep v) := by
  rw [rest,E.fold_prepend]
  simp only [AddMonoidHom.neg_apply,sub_eq_add_neg];rfl

lemma boundary_root (i : I) (z : M) : E.boundary W keep (root K i z) = root K i (W.d z) := by
  rw [boundary,AddMonoidHom.add_apply,AddMonoidHom.add_apply,E.first_root,E.rest_root,
    zero_add,zero_add,AddMonoidHom.comp_apply,post_root,E.parity_root]

end Alphabet
end FiniteOrderTools.Paths
