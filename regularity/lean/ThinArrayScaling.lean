import ThinArrayTail
import RapidLinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Changing the scale of the narrow directions

Multiplying the narrow variables by exp(w) and leaving the passive
variables fixed sends the anisotropic box to an ordinary ball. The
forward and inverse linear costs are at most exponential in w in
each fixed derivative order.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Set Metric Real

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]
  {a : Weight I} {w : Witness a} {x y : I → Diff (D × P)}

def stretch (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] (t : ℝ) :
    (D × P) ≃L[ℝ] (D × P) :=
  ((LinearEquiv.smulOfUnit (Units.mk0 (exp t) (exp_ne_zero t)) : D ≃ₗ[ℝ] D).prodCongr
    (LinearEquiv.refl ℝ P)).toContinuousLinearEquiv

lemma stretch_apply (t : ℝ) (z : D × P) : stretch D P t z = (exp t • z.1,z.2) := rfl

lemma stretch_inv (t : ℝ) : (stretch D P t).symm = stretch D P (-t) := by
  apply ContinuousLinearEquiv.ext
  funext z
  rw [stretch_apply,exp_neg]
  rfl

lemma stretch_norm (t : ℝ) :
    ‖(stretch D P t).toContinuousLinearMap‖ ≤ exp |t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro z
  change ‖stretch D P t z‖ ≤ _
  rw [stretch_apply,Prod.norm_def,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  refine max_le ?_ ?_
  · exact mul_le_mul (exp_le_exp.mpr (le_abs_self _)) (norm_fst_le z)
      (norm_nonneg _) (exp_pos _).le
  · exact (norm_snd_le z).trans
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp_iff.mpr (abs_nonneg _)))

lemma stretch_maps (t R : ℝ) : MapsTo (stretch D P t) (box D P t R) (closedBall 0 R) := by
  intro z hz
  obtain ⟨h,k⟩ := box_iff.mp hz
  rw [mem_closedBall_zero_iff,stretch_apply,Prod.norm_def,norm_smul,Real.norm_of_nonneg
    (exp_pos _).le]
  exact max_le ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq
    (by rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul])) k

lemma shrink_maps (t R : ℝ) :
    MapsTo (stretch D P t).symm (closedBall 0 R) (box D P t R) := by
  intro z hz
  rw [mem_closedBall_zero_iff,Prod.norm_def] at hz
  rw [stretch_inv,stretch_apply,box_iff,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact ⟨mul_le_mul_of_nonneg_left (le_of_max_le_left hz) (exp_pos _).le,le_of_max_le_right hz⟩

lemma fixes_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {V : Set F}
    (e : E ≃L[ℝ] F) {g : Diff E} (hg : Fixes U g) (h : MapsTo e U V) :
    Fixes V (linearChange e g) := by
  intro x hx
  have he : e.symm x ∉ U := fun u => hx (by simpa using h u)
  change e (act g (e.symm x)) = x
  rw [hg _ he,e.apply_symm_apply]

lemma stretch_cost {d : I → ℝ} (ht : ∀ i, |d i| ≤ w.val i) :
    Moderate w.val (fun i => ‖(stretch D P (d i)).toContinuousLinearMap‖) := by
  refine ⟨fun _ => norm_nonneg _,1,1,zero_le_one,zero_le_one,?_⟩
  intro i
  rw [one_mul,one_mul]
  exact (stretch_norm _).trans (exp_le_exp.mpr (ht i))

lemma change_decay {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (e : I → E ≃L[ℝ] F) {u : I → Diff E} (h : Decays w.val u)
    (a : Moderate w.val (fun i => ‖(e i).toContinuousLinearMap‖))
    (b : Moderate w.val (fun i => ‖(e i).symm.toContinuousLinearMap‖)) :
    Decays w.val (fun i => linearChange (e i) (u i)) := by
  apply gauge_sub.mpr
  intro n
  have hcost := a.mul ((b.add_one w.nonneg).pow n)
  exact (hcost.cost (gauge_sub.mp h n) (fun _ => gauge_nn _ _)).smaller
    (fun i => linear_gauge _ _ _)

lemma stretch_both {d : I → ℝ} (ht : ∀ i, |d i| ≤ w.val i) (h : Both w.val x) :
    Both w.val (fun i => linearChange (stretch D P (d i)) (x i)) := by
  let e := fun i => stretch D P (d i)
  have hf : Moderate w.val (fun i => ‖(e i).toContinuousLinearMap‖) := stretch_cost ht
  have hg : Moderate w.val (fun i => ‖(e i).symm.toContinuousLinearMap‖) := by
    simp only [e,stretch_inv]
    exact stretch_cost (d:=fun i => -d i) (fun i => by rw [abs_neg]; exact ht i)
  refine ⟨change_decay e h.1 hf hg,?_⟩
  have he : (fun i => linearChange (stretch D P (d i)) (x i))⁻¹ =
      fun i => linearChange (e i) (x⁻¹ i) := by
    funext i;rw [Pi.inv_apply,Pi.inv_apply,map_inv]
  rw [he]
  exact change_decay e h.2 hf hg

end HaefligerThurston.ThinArray
