import EvaluationBandMap
import EvaluationTwist
import Mathlib.Algebra.Polynomial.Monic
/-!
# Jacobi for the cutoff bracket, and evaluation of arbitrary Lie polynomials
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf Polynomial
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {D : Chart ι A} {z : A} {n : ℕ}

omit [Fintype ι] in
def identity (D : Chart ι A) : DiffMap D D := ⟨RingHom.id _,fun _ _ => rfl,fun _ => rfl⟩

lemma twist_jacobi_regular (D : Chart ι A) {c : A} (h : IsLeftRegular c) (P Q U : ι → A) :
    twist D c (twist D c P Q) U =
      twist D c P (twist D c Q U) - twist D c Q (twist D c P U) := by
  suffices e : c • twist D c (twist D c P Q) U =
      c • (twist D c P (twist D c Q U) - twist D c Q (twist D c P U)) by
    funext i;exact h (congrFun e i)
  simp only [smul_sub,twist_intertwines]
  exact vf_jacobi _ _ _ _

/-- Add one independent, spatially constant variable before canceling.
The specialization at zero is valid even for a genuine cutoff vanishing
on an open set. -/
theorem twist_jacobi (D : Chart ι A) (c : A) (P Q U : ι → A) :
    twist D c (twist D c P Q) U =
      twist D c P (twist D c Q U) - twist D c Q (twist D c P U) := by
  let φ := Poly.extend (identity D) (show Flat D 0 from fun _ => map_zero _)
  have ha : φ.hom (X + C c) = c := by
    rw [map_add, Poly.extend_X, Poly.extend_C,zero_add];rfl
  have hb (V : ι → A) : φ.hom ∘ (C ∘ V) = V := by
    funext i; rw [Function.comp_apply, Function.comp_apply,Poly.extend_C];rfl
  have e := twist_jacobi_regular (Poly.poly D) (monic_X_add_C c).isRegular.left
    (C ∘ P) (C ∘ Q) (C ∘ U)
  have he := congrArg (fun V => φ.hom ∘ V) e
  have aux (V W : ι → A[X]) : φ.hom ∘ (V-W) = φ.hom ∘ V - φ.hom ∘ W := by
    funext i; simp only [Function.comp_apply,Pi.sub_apply,map_sub]
  simp only [aux, φ.twist_map, ha, hb] at he
  exact he

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] (P : L →ₗ[ℚ] (ι → A))

lemma tree_law (hz : Flat D z) (hp : ∀ x y,
    Close z n (P ⁅x,y⁆) (vfBracket D (P x) (P y))) (x y : L) (t : Term) :
    Close z n (P (t.eval x y)) (tree D 1 (P x) (P y) t) := by
  induction t with
  | first | second => exact fun _ => Cong.refl _ _ _
  | bracket a b ha hb =>
    rw [Term.eval,tree,one_smul]
    exact fun i => (hp _ _ i).trans (Close.bracket hz ha hb i)

lemma map_law (hz : Flat D z) (hp : ∀ x y,
    Close z n (P ⁅x,y⁆) (vfBracket D (P x) (P y))) (x y : L) (ts : Terms) :
    Close z n (P (law ts x y)) (merge D 1 ts (P x) (P y)) := by
  have e : Close z n (P (Hopf.correction x y ts)) (extra D 1 (P x) (P y) ts) := by
    induction ts with
    | nil => rw [Hopf.correction,map_zero,extra];exact fun _ => Cong.refl _ _ _
    | cons t ts ih =>
      obtain ⟨q,a,b⟩ := t
      rw [Hopf.correction,extra,map_add,map_smul]
      exact fun i => ((tree_law P hz hp x y (.bracket a b) i).smul q).add (ih i)
  rw [law,merge,map_add,map_add]
  exact fun i => (Cong.refl _ _ _).add (e i)

namespace Poly
open Sharp
variable {S : Submodule ℚ (ι → A)} (s : Region D S) {a N : ℕ}

lemma polynomial_law (x y : Band s a N) (ts : Terms) :
    Close (X : A[X]) N (polynomial s a N (law ts x y))
      (merge (poly D) 1 ts (polynomial s a N x) (polynomial s a N y)) :=
  map_law _ (flat D) (polynomial_bracket s) x y ts

end Poly
end HaefligerThurston.Evaluation
