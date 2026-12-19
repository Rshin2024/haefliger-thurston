import HopfDynkin
import HopfEuler
import EvaluationBCH

/-!
# Universal finite Baker–Campbell–Hausdorff certificate

No associativity, nilpotent comparison or Lie-series theorem is an
input to this certificate. It applies to arbitrary associative rational
algebras when sufficiently long words in the two inputs vanish.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Dynkin
variable {A B : Type} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
  {x y : A} {n : ℕ}

omit [Algebra ℚ A] [Algebra ℚ B] in
lemma term_map (f : A →+* B) (x y : A) (t : Term) :
    f (t.eval x y) = t.eval (f x) (f y) := by
  induction t with
  | first | second => rfl
  | bracket u v hu hv =>
    rw [Term.eval,Term.eval,Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul,hu,hv]

lemma correction_map (f : A →+* B) (x y : A) (ts : Terms) :
    f (correction x y ts) = correction (f x) (f y) ts := by
  induction ts with
  | nil => exact map_zero f
  | cons t ts ih =>
    obtain ⟨c,u,v⟩ := t
    rw [correction,correction,map_add,map_rat_smul,ih]
    exact congrArg (fun a => c • a + correction (f x) (f y) ts) (term_map f x y (.bracket u v))

lemma atOne_law (x y : A) (ts : Terms) :
    atOne A (law ts (tagged x) (tagged y)) = law ts x y := by
  rw [law,map_add,map_add,correction_map,atOne_tagged,atOne_tagged,law]

theorem exp_polynomial (h : ∀ l : List Bool, n ≤ l.length → word x y l = 0) :
    exp (law (polynomial n) x y) = exp x * exp y := by
  let E := taggedEuler h
  have hz : IsNilpotent (law (polynomial n) (tagged x) (tagged y)) := ⟨n,E.nil (depth_law _ _ _)⟩
  have hx : IsNilpotent (tagged x) := ⟨n,E.nil (left_mem _ _)⟩
  have hy : IsNilpotent (tagged y) := ⟨n,E.nil (right_mem _ _)⟩
  have e := congrArg (atOne A) (solve E)
  rwa [map_exp hz,map_mul,map_exp hx,map_exp hy,atOne_law,atOne_tagged,atOne_tagged] at e

theorem certificate (n : ℕ) : Evaluation.BCH n (polynomial n) := by
  intro A _ _ x y h
  exact exp_polynomial h

end Dynkin

theorem bch_exists (n : ℕ) : ∃ ts : Terms, Normalized ts ∧ Evaluation.BCH n ts :=
  ⟨Dynkin.polynomial n, Dynkin.normalized n, Dynkin.certificate n⟩

end HaefligerThurston.Hopf
