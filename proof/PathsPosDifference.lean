import PathsPosOrbit

/-!
# Finite splitting of exterior differences

A nonzero normalized simplex determines its admissible germ. The
zero class need not determine a germ. In each germ admitting a
representative with zero normalized class we choose such a
representative as the reference. This gives a price of two with
no identification of different nonzero germs.
-/

noncomputable section
namespace HaefligerThurston.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

structure Difference (A T : Type) [AddCommGroup A] where
  val : T → A
  basis : A →+ A →₀ ℤ
  basic : ∀ t, basis (val t) = symbol (val t)
  rel : T → T → Prop
  equiv : Equivalence rel
  collision : ∀ t u, val t = val u → val t ≠ 0 → rel t u

namespace Difference
variable {A T : Type} [AddCommGroup A] (Y : Difference A T) {x y : T}

def atom (a : A) := ∃ x y, Y.rel x y ∧ a = Y.val x - Y.val y

def germ (x : T) : Set T := {u | Y.rel x u}

lemma germ_eq (e : Y.rel x y) : Y.germ x = Y.germ y := by
  ext u
  exact ⟨fun h => Y.equiv.trans (Y.equiv.symm e) h,fun h => Y.equiv.trans e h⟩

def ref (s : Set T) : A :=
  if ∃ y ∈ s, Y.val y = 0 then 0 else if h : s.Nonempty then Y.val h.choose else 0

lemma chosen (x : T) : ∃ y, Y.rel x y ∧ Y.val y = Y.ref (Y.germ x) := by
  have a : (Y.germ x).Nonempty := ⟨x,Y.equiv.refl _⟩
  rw [ref,dite_eq_left a]
  split
  · assumption
  exact ⟨_,a.choose_spec,rfl⟩

def reference (a : A) : A :=
  if a=0 then 0 else if h : ∃ x, Y.val x=a then Y.ref (Y.germ h.choose) else 0

lemma reference_eq (x : T) : Y.reference (Y.val x) = Y.ref (Y.germ x) := by
  by_cases e : Y.val x=0
  · have k : ∃ y ∈ Y.germ x, Y.val y=0 := ⟨x,Y.equiv.refl _,e⟩
    rw [reference,ite_eq_left e,ref,ite_eq_left k]
  have h : ∃ y, Y.val y = Y.val x := ⟨x,rfl⟩
  have t := Y.germ_eq (Y.collision x h.choose h.choose_spec.symm e)
  rw [reference,ite_eq_right e,dite_eq_left h,t]

lemma centered (x : T) : Y.atom (Y.val x - Y.reference (Y.val x)) := by
  obtain ⟨y,e,q⟩ := Y.chosen x
  exact ⟨x,y,e,by rw [Y.reference_eq,q]⟩

lemma equal_refs (e : Y.rel x y) : Y.reference (Y.val x) = Y.reference (Y.val y) := by
  rw [Y.reference_eq,Y.reference_eq,Y.germ_eq e]

def encode : A →+ A →₀ ℤ :=
  (liftAddHom fun a => singleAddHom (a - Y.reference a)).comp Y.basis

lemma encode_val (x : T) :
    Y.encode (Y.val x) = if Y.val x=0 then 0 else single (Y.val x-Y.reference (Y.val x)) 1 := by
  rw [encode,AddMonoidHom.comp_apply,Y.basic,symbol]
  split
  · rw [map_zero]
  rw [liftAddHom_apply_single];rfl

lemma encode_linear (x : T) : linear _ (Y.encode (Y.val x)) = Y.val x-Y.reference (Y.val x) := by
  rw [Y.encode_val]
  split
  · rename_i e
    rw [map_zero,reference,ite_eq_left e,e,sub_zero]
  rw [linear_one,one_smul]

lemma encode_price (x : T) : Terms (unit Y.atom) 1 (Y.encode (Y.val x)) := by
  rw [Y.encode_val]
  split
  · exact Terms.empty
  exact Terms.single ⟨_,Y.centered x,rfl⟩

lemma encode_fix {a : A} (e : Y.atom a) : linear _ (Y.encode a) = a := by
  obtain ⟨x,y,h,rfl⟩ := e
  rw [map_sub,map_sub,Y.encode_linear,Y.encode_linear,Y.equal_refs h]
  abel

lemma encode_bound {a : A} (e : Y.atom a) : Terms (unit Y.atom) 2 (Y.encode a) := by
  obtain ⟨x,y,_,rfl⟩ := e
  rw [map_sub];exact (Y.encode_price x).sub (Y.encode_price y)

theorem split : Splits Y.atom Y.atom 2 := by
  intro S h
  exact ⟨Y.encode,fun x hx => ⟨Y.encode_fix (h _ hx),Y.encode_bound (h _ hx)⟩⟩

end Difference

lemma Splits.change {A : Type} [AddCommGroup A] {P Q P' Q' : A → Prop} {n m : ℕ}
    (s : Splits P Q n) (p : ∀ a, P' a → P a) (q : ∀ a, Q a → Q' a) (h : n≤m) :
    Splits P' Q' m := by
  intro S b
  obtain ⟨e,a⟩ := s S fun x g => p x (b x g)
  refine ⟨e,fun x g => ⟨(a x g).1,?_⟩⟩
  exact (((a x g).2.relax fun _ w => by
    obtain ⟨u,t,rfl⟩ := w; exact ⟨u,q u t,rfl⟩)).enlarge h

end HaefligerThurston.Paths.Pos
