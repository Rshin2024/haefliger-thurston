import GermFiber
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Real inner products in moving linear coordinates

A symmetric positive form is stored by its continuous linear rows.
Continuity in a parameter means joint continuity upon evaluation at
two continuous vector fields.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction
open scoped Topology unitInterval RealInnerProductSpace

abbrev G (n : ℕ) := Geometric.GL (Model n)
abbrev End (n : ℕ) := Model n →L[ℝ] Model n

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def orthogonal (n : ℕ) : Subgroup (G n) where
  carrier := {a | ∀ x y, ⟪a.val x,a.val y⟫ = ⟪x,y⟫}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} ha hb x y := (ha (b.val x) (b.val y)).trans (hb x y)
  inv_mem' {a} ha x y := by
    have e := ha ((a⁻¹).val x) ((a⁻¹).val y)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,Units.mul_inv] at e
    exact e.symm

lemma cancel_inv (a : G n) (x : Model n) : a.val ((a⁻¹).val x) = x :=
  (ContinuousLinearEquiv.ofUnit a).apply_symm_apply x

lemma inv_cancel (a : G n) (x : Model n) : (a⁻¹).val (a.val x) = x :=
  (ContinuousLinearEquiv.ofUnit a).symm_apply_apply x

lemma nonsingular (a : G n) {x : Model n} (h : x ≠ 0) : a.val x ≠ 0 :=
  (map_ne_zero_iff _ (ContinuousLinearEquiv.ofUnit a).injective).mpr h

def axis (i : Fin n) : Model n := EuclideanSpace.basisFun (Fin n) ℝ i

lemma axis_ne_zero (i : Fin n) : axis i ≠ 0 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.ne_zero i

lemma inner_axis (i j : Fin n) : ⟪axis i,axis j⟫ = if i = j then 1 else 0 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite i j

structure Form (n : ℕ) where
  row : Model n → Model n →L[ℝ] ℝ
  symm : ∀ x y, row x y = row y x
  positive : ∀ x, x ≠ 0 → 0 < row x x

namespace Form
variable (b : Form n)

lemma ext {a b : Form n} (h : ∀ x y, a.row x y = b.row x y) : a = b := by
  have e : a.row = b.row := funext fun x => ContinuousLinearMap.ext (h x)
  cases a
  cases b
  congr

def standard (n : ℕ) : Form n :=
  ⟨innerSL ℝ,fun x y => real_inner_comm y x,fun _ h => real_inner_self_pos.mpr h⟩

def change (M : G n) : Form n where
  row x := (b.row ((M⁻¹).val x)).comp (M⁻¹).val
  symm _ _ := b.symm _ _
  positive _ h := b.positive _ (nonsingular _ h)

lemma change_apply (M : G n) (x y : Model n) :
    (b.change M).row x y = b.row ((M⁻¹).val x) ((M⁻¹).val y) := rfl

lemma change_one : b.change 1 = b := ext fun _ _ => rfl

lemma change_mul (M N : G n) : b.change (M*N) = (b.change N).change M := by
  apply ext
  intro x y
  simp only [change_apply,mul_inv_rev,Units.val_mul,mul_apply_eq_comp]

def Varies (b : X → Form n) : Prop :=
  ∀ (u v : X → Model n), Continuous u → Continuous v →
    Continuous (fun x => (b x).row (u x) (v x))

lemma Varies.change {b : X → Form n} (h : Varies b) {M : X → G n} (c : Continuous M) :
    Varies (fun x => (b x).change (M x)) := by
  intro u v hu hv
  have d : Continuous (fun x => ((M x)⁻¹).val) := Units.continuous_val.comp c.inv
  exact h _ _ (d.clm_apply hu) (d.clm_apply hv)

end Form
end HaefligerThurston.Geometric.OrthoReduction
