import PathsPosJoint
import PathsLevelPrice

/-!
# Integral labels after quotienting normalized plots by translations

Assign one symbol to each nonzero orbit of a simplex. The assignment
descends by the actual translation law. It therefore splits any
collection of such labels, including an arbitrary restriction on the
admissible plots or on the surrounding horizontal keys.
-/

noncomputable section
namespace HaefligerThurston.Paths.Pos
open Refinement Refinement.Tuples Diagram
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical Diagram

variable {G H : Type} [Monoid G] [Monoid H] (π : G →* H)
  {X A B I : Type} [AddCommGroup A] [AddCommGroup B]

def symbol (a : A) : A →₀ ℤ := if a=0 then 0 else single a 1

lemma symbol_zero : symbol (0:A) = 0 := ite_eq_left rfl

lemma symbol_linear (a : A) : linear _ (symbol a) = a := by
  rw [symbol]
  split
  · rw [map_zero];symm;assumption
  rw [linear_one,one_smul]

lemma symbol_terms {P : A → Prop} {m : ℕ} (b : 1 ≤ m) {a : A} (e : P a) :
    Terms (unit P) m (symbol a) := by
  rw [symbol]
  split
  · exact Terms.empty
  exact (Terms.single ⟨a,e,rfl⟩).enlarge b

def orbitRaw : Chains π →+ Orbit π →₀ ℤ :=
  applyCell (fun c => symbol (orbit π (generator c))) (by
    intro c h;rw [erase h,map_zero,symbol_zero])

lemma raw_on (F : Family π X) (l : List X) :
    orbitRaw π (draw F (simplex l)) = symbol (orbit π (draw F (simplex l))) := by
  rw [draw_list,orbitRaw,apply_gen]

lemma raw_translate (g : G) (v : Chains π) : orbitRaw π (v * Diagram.vertex π g) = orbitRaw π v := by
  induction v using Diagram.induction with
  | zero => simp
  | neg _ e => rw [neg_mul,map_neg,e,map_neg]
  | add _ _ a b => rw [add_mul,map_add,map_add,a,b]
  | init n F => rw [move_draw,raw_on,raw_on,← move_draw,orbit_same]

def orbitBasis : Orbit π →+ Orbit π →₀ ℤ := Diagram.descend (orbitRaw π) (raw_translate π)

lemma basis_orbit (a : Chains π) : orbitBasis π (orbit π a) = orbitRaw π a := rfl

lemma basis_mark {d : ℕ} {a : Orbit π} (e : Plots.mark π d a) :
    orbitBasis π a = symbol a := by
  obtain ⟨_,⟨X,F,l,_,rfl⟩,rfl⟩ := e
  rw [basis_orbit,raw_on]

lemma basis_identity (a : Orbit π) : linear _ (orbitBasis π a) = a := by
  obtain ⟨v,rfl⟩ := Diagram.onto π a
  rw [basis_orbit]
  induction v using Diagram.induction with
  | zero => simp
  | neg _ h => simp only [map_neg,h]
  | add _ _ a b => simp only [map_add,a,b]
  | init n F => rw [raw_on,symbol_linear]

def groupBy (I : Type) (L : A →+ A →₀ ℤ) : (I →₀ A) →+ (I →₀ A) →₀ ℤ :=
  liftAddHom fun i =>
    (liftAddHom fun a => singleAddHom (single i a)).comp L

lemma groupBy_single (i : I) (L : A →+ A →₀ ℤ) (a : A) :
    groupBy I L (single i a) =
      liftAddHom (fun b => singleAddHom (single i b)) (L a) := by
  rw [groupBy,liftAddHom_apply_single];rfl

lemma groupBy_symbol (i : I) {L : A →+ A →₀ ℤ} {a : A} (e : L a = symbol a) :
    groupBy I L (single i a) = symbol (single i a) := by
  rw [groupBy_single,e,symbol,symbol]
  simp only [Finsupp.single_eq_zero]
  split
  · rw [map_zero]
  rw [liftAddHom_apply_single];rfl

lemma splits_of_basis {P : A → Prop} {m : ℕ} (b : 1 ≤ m) (L : A →+ A →₀ ℤ)
    (e : ∀ a, P a → L a = symbol a) : Splits P P m := by
  intro S h
  refine ⟨L,fun a ha => ?_⟩
  rw [e a (h a ha)]
  exact ⟨symbol_linear _,symbol_terms b (h a ha)⟩

lemma splits_orbit {P : (I →₀ Orbit π) → Prop} {m : ℕ} (b : 1 ≤ m)
    (e : ∀ v, P v → ∃ i a n, Plots.mark π n a ∧ single i a = v) : Splits P P m := by
  apply splits_of_basis b (groupBy I (orbitBasis π))
  intro v h
  obtain ⟨i,a,n,t,rfl⟩ := e _ h
  exact groupBy_symbol _ (basis_mark π t)

end HaefligerThurston.Paths.Pos
