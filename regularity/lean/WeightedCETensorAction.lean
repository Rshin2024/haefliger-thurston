import WeightedCEAlternating

/-!
# Equivariance of the tensor/exterior comparison
-/

namespace HaefligerThurston.WeightedCE.Tensor
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
  {I : Submodule ℚ L} {p : ℕ} {z : T L} {u : E L}

def actionStep (x : L) : L →ₗ[ℚ] T L × T L →ₗ[ℚ] T L :=
  LinearMap.mk₂ ℚ (fun y w => letter ⁅x,y⁆ * w.1 + letter y * w.2)
    (by intros; simp only [lie_add,map_add,add_mul]; abel)
    (by intros; simp [lie_smul,smul_add])
    (by intros; simp only [Prod.fst_add,Prod.snd_add,mul_add]; abel)
    (by intros; simp [smul_add])

def action (x : L) := fold (actionStep x) 0

lemma action_cons (x y : L) (z : T L) : action x (letter y * z) =
    letter ⁅x,y⁆ * z + letter y * action x z := by
  unfold action; rw [fold_cons]; rfl

@[simp] lemma action_scalar (x : L) (r : ℚ) : action x (algebraMap ℚ _ r) = 0 := by
  rw [action,fold_scalar,smul_zero]

@[simp] lemma action_one (x : L) : action x 1 = 0 := fold_one _ _

@[simp] lemma action_letter (x y : L) : action x (letter y) = letter ⁅x,y⁆ := by
  simpa using action_cons x y 1

lemma action_mem (s : Stable I) (x : L) (hz : z ∈ power I p) : action x z ∈ power I p := by
  induction hz using power_induction with
  | scalar r => rw [action_scalar]; exact Submodule.zero_mem _
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ y _ hy hw ih =>
    rw [action_cons]
    exact Submodule.add_mem _ (tensor_cons (s x y hy) hw) (tensor_cons hy ih)

lemma action_comm (x y : L) (z : T L) :
    action x (action y z) = action ⁅x,y⁆ z + action y (action x z) := by
  induction z using Tensor.induction with
  | scalar r => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel
  | cons a z ih =>
    simp only [action_cons,map_add,ih,mul_add]
    rw [leibniz_lie x y a,map_add,add_mul]
    abel

lemma action_ins (x y : L) (z : T L) :
    action x (ins y z) = ins ⁅x,y⁆ z + ins y (action x z) := by
  induction z using Tensor.induction with
  | scalar r => rw [ins_scalar,map_smul,action_letter,ins_scalar,action_scalar,map_zero,add_zero]
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel
  | cons a z ih =>
    simp only [action_cons,map_add,ins_cons,map_sub,ih,mul_add]
    abel

theorem project_action (x : L) (z : T L) : project (action x z) = act x (project z) := by
  induction z using Tensor.induction with
  | scalar r => rw [action_scalar,map_zero,AlgHom.commutes,act_scalar]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | cons a z ih =>
    simp only [action_cons,map_add,map_mul,project_letter,ih,act_cons]

theorem alt_action (x : L) (u : E L) : alt (act x u) = action x (alt u) := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r => rw [act_scalar,map_zero,alt_scalar,action_scalar]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul u y ih =>
    rw [act_cons,map_add,alt_cons,alt_cons,alt_cons,ih,action_ins]

theorem section_action (x : L) (p : ℕ) (u : E L) :
    sectionAt p (act x u) = action x (sectionAt p u) := by
  rw [sectionAt,LinearMap.smul_apply,LinearMap.smul_apply,alt_action,map_smul]

end
end HaefligerThurston.WeightedCE.Tensor
