import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-! The actual compactly supported smooth diffeomorphism group of a
finite-dimensional real normed space, with its faithful point action. -/
noncomputable section
namespace HaefligerThurston.Rapid
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Inside (g : Equiv.Perm E) (r : ℝ) := ∀ x : E, r < ‖x‖ → g x = x

omit [NormedSpace ℝ E] in
lemma Inside.inv {g : Equiv.Perm E} {r : ℝ} (h : Inside g r) : Inside g⁻¹ r := by
  intro x hx
  change g.symm x = x
  exact g.symm_apply_eq.mpr (h x hx).symm

omit [NormedSpace ℝ E] in
lemma Inside.mul {g h : Equiv.Perm E} {r s : ℝ} (a : Inside g r) (b : Inside h s) :
    Inside (g*h) (max r s) := by
  intro x hx
  rw [Equiv.Perm.mul_apply,b x ((le_max_right r s).trans_lt hx)]
  exact a x ((le_max_left r s).trans_lt hx)

def group (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Subgroup (Equiv.Perm E) where
  carrier := {g | ContDiff ℝ ∞ (fun x => g x) ∧ ContDiff ℝ ∞ (fun x => g⁻¹ x) ∧
    ∃ r, Inside g r}
  one_mem' := ⟨contDiff_id,contDiff_id,0,fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨h,h',r,hr⟩ ⟨k,k',s,hs⟩
    exact ⟨h.comp k,by rw [mul_inv_rev];exact k'.comp h',_,hr.mul hs⟩
  inv_mem' := by
    rintro x ⟨h,h',r,hr⟩
    exact ⟨h',by rw [inv_inv];exact h,_,hr.inv⟩

abbrev Diff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(group E)

def act (g : Diff E) : E → E := fun x => g • x

lemma smooth (g : Diff E) : ContDiff ℝ ∞ (act g) := g.property.1

def move (g : Diff E) : E → E := act g - id
lemma smooth_move (g : Diff E) : ContDiff ℝ ∞ (move g) := (smooth g).sub contDiff_id

lemma support (g : Diff E) : ∃ r, Inside g.val r := g.property.2.2

lemma acts (g h : Diff E) : act (g*h) = act g ∘ act h := rfl
lemma move_apply (g : Diff E) (x : E) : move g x = g • x - x := rfl
lemma move_mul (g h : Diff E) : move (g*h) = move g ∘ act h + move h := by
  funext x
  simp only [move,act,Pi.sub_apply,Pi.add_apply,Function.comp_apply,id_eq,mul_smul]
  abel

end HaefligerThurston.Rapid
