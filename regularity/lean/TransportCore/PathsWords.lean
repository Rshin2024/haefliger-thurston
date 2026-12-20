import TransportCore.PathsAlphabet

/-!
# Ordered paths with multilinear coefficient slots

The key stores a source followed by (arrow label, next object) pairs.
Coefficients lie at the source. Inserting one arrow extends linearly
from the actual integral basis of the morphism complex.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp

abbrev Key (I K : Type) := I × List (K × I)
abbrev Chain (I K M : Type) [Zero M] := Key I K →₀ M

variable {I K M V A : Type} [AddCommGroup M] [AddCommGroup V] [Ring A]
  {D : DGA A} {L : Shape D}

def root (K : Type) (i : I) : M →+ Chain I K M := singleAddHom (i,[])

def step (i : I) (k : K) (p : Key I K) : Key I K := (i,(k,p.1)::p.2)

def head (i : I) (k : K) : Chain I K M →+ Chain I K M :=
  liftAddHom fun p => singleAddHom (step i k p)

lemma head_single (i : I) (k : K) (p : Key I K) (z : M) :
    head i k (single p z) = single (step i k p) z := liftAddHom_apply_single _ _ _

namespace Alphabet
variable (E : Alphabet L K)

def prepend (i : I) : A →+ Chain I K M →+ Chain I K M := E.lift (head i)

lemma prepend_atom (i : I) (k : K) :
    E.prepend (M:=M) i (E.atom k) = head i k := E.lift_atom _ _

lemma prepend_single (i : I) (k : K) (p : Key I K) (z : M) :
    E.prepend i (E.atom k) (single p z) = single (step i k p) z := by
  rw [E.prepend_atom,head_single]

lemma prepend_root (i j : I) (k : K) (z : M) :
    E.prepend i (E.atom k) (root K j z) = single (i,[(k,j)]) z :=
  E.prepend_single _ _ _ _

variable (b : I → M →+ V) (F : I → A →+ Chain I K M →+ V) (H : I → A →+ V →+ V)

def foldAt : I → List (K × I) → M →+ V
  | i, [] => b i
  | i, (k,j)::xs => (F i (E.atom k)).comp (singleAddHom (j,xs)) +
      (H i (E.atom k)).comp (foldAt j xs)

def fold : Chain I K M →+ V := liftAddHom fun p => E.foldAt b F H p.1 p.2

lemma fold_single (p : Key I K) (z : M) :
    E.fold b F H (single p z) = E.foldAt b F H p.1 p.2 z :=
  liftAddHom_apply_single _ _ _

lemma fold_root (i : I) (z : M) : E.fold b F H (root K i z) = b i z :=
  E.fold_single _ _ _ (i,[]) _

lemma fold_arrow (i : I) (k : K) (x : Chain I K M) :
    E.fold b F H (E.prepend i (E.atom k) x) =
      F i (E.atom k) x + H i (E.atom k) (E.fold b F H x) := by
  refine each_eq (v:=x) ((E.fold b F H).comp (E.prepend i (E.atom k)))
    (F i (E.atom k) + (H i (E.atom k)).comp (E.fold b F H)) ?_
  rintro ⟨j,l⟩ _
  rw [AddMonoidHom.comp_apply,E.prepend_single,E.fold_single,
    AddMonoidHom.add_apply,AddMonoidHom.comp_apply,E.fold_single]
  rfl

lemma fold_prepend (i : I) (a : A) (x : Chain I K M) :
    E.fold b F H (E.prepend i a x) = F i a x + H i a (E.fold b F H x) := by
  let atX := (AddMonoidHom.eval x).comp (E.prepend i)
  let left := (E.fold b F H).comp atX
  let right := (AddMonoidHom.eval x).comp (F i) +
    (AddMonoidHom.eval (E.fold b F H x)).comp (H i)
  have e : left = right := E.ext fun k => E.fold_arrow b F H i k x
  exact DFunLike.congr_fun e a

lemma induction {P : Chain I K M → Prop} (x : Chain I K M)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (start : ∀ i z, P (root K i z))
    (cons : ∀ i k v, P v → P (E.prepend i (E.atom k) v)) : P x := by
  have h (p : Key I K) (z : M) : P (single p z) := by
    rcases p with ⟨i,l⟩
    induction l generalizing i with
    | nil => exact start _ _
    | cons t l ih =>
      obtain ⟨k,j⟩ := t
      have h := cons i k _ (ih j)
      rw [E.prepend_single] at h
      exact h
  induction x using Finsupp.induction with
  | zero => exact zero
  | single_add p z u _ _ ih => exact add _ _ (h p z) ih

end Alphabet

def post (I K : Type) (f : M →+ V) : Chain I K M →+ Chain I K V :=
  liftAddHom (fun p => (singleAddHom p).comp f)

lemma post_single (f : M →+ V) (p : Key I K) (x : M) :
    post I K f (single p x) = single p (f x) := liftAddHom_apply_single _ _ _

lemma post_root (f : M →+ V) (i : I) (x : M) :
    post I K f (root K i x) = root K i (f x) := post_single _ _ _

lemma post_prepend (E : Alphabet L K) (f : M →+ V) (i : I) (a : A) (x : Chain I K M) :
    post I K f (E.prepend i a x) = E.prepend i a (post I K f x) := by
  let u := (post I K f).comp ((AddMonoidHom.eval x).comp (E.prepend i))
  let v := (AddMonoidHom.eval (post I K f x)).comp (E.prepend i)
  have e : u = v := by
    apply E.ext
    intro k
    refine each_eq (v:=x) ((post I K f).comp (E.prepend i (E.atom k)))
      ((E.prepend i (E.atom k)).comp (post I K f)) ?_
    intro p _
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,E.prepend_single,post_single,
      post_single,E.prepend_single]
  exact DFunLike.congr_fun e a

end FiniteOrderTools.Paths
