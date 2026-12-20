import WeightedCETensorAction
import WeightedCEGrade

/-!
# The CE boundary with diagonal tensor coefficients

Use U ⊗ V with U the exterior algebra of the polynomial letters and V
the ordinary tensor algebra of supported letters, in a common ambient
Lie algebra. Front insertion and the diagonal infinitesimal action
implement the Cartan recursion.
-/

namespace HaefligerThurston.WeightedCE.Tensor
noncomputable section
open ExteriorAlgebra
open scoped TensorProduct

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]

abbrev Chains (L : Type) [LieRing L] [LieAlgebra ℚ L] := E L ⊗[ℚ] T L

def front (x : L) : Chains L →ₗ[ℚ] Chains L :=
  TensorProduct.map (Grading.leftMul (ι ℚ x)) LinearMap.id

def diag (x : L) : Chains L →ₗ[ℚ] Chains L :=
  TensorProduct.map (act x) LinearMap.id + TensorProduct.map LinearMap.id (action x)

lemma front_tmul (x : L) (u : E L) (v : T L) :
    front x (u ⊗ₜ[ℚ] v) = (ι ℚ x * u) ⊗ₜ[ℚ] v := by
  rw [front,TensorProduct.map_tmul]; rfl

lemma diag_tmul (x : L) (u : E L) (v : T L) :
    diag x (u ⊗ₜ[ℚ] v) = (act x u) ⊗ₜ[ℚ] v + u ⊗ₜ[ℚ] (action x v) := by
  rw [diag,LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul]; rfl

lemma front_add (x y : L) (v : Chains L) : front (x+y) v = front x v + front y v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp only [front_tmul,map_add,add_mul,TensorProduct.add_tmul]
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

lemma front_smul (r : ℚ) (x : L) (v : Chains L) : front (r • x) v = r • front x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [front_tmul,front_tmul,map_smul,smul_mul_assoc,TensorProduct.smul_tmul']
  | add _ _ ha hb => rw [map_add,ha,hb,map_add,smul_add]

lemma action_add (x y : L) (v : T L) : action (x+y) v = action x v + action y v := by
  induction v using Tensor.induction with
  | scalar r => simp
  | add _ _ ha hb => rw [map_add,ha,hb,map_add,map_add]; abel
  | cons _ _ ih =>
    rw [action_cons,action_cons,action_cons,add_lie,map_add,add_mul,ih,mul_add]; abel

lemma action_smul (r : ℚ) (x : L) (v : T L) : action (r • x) v = r • action x v := by
  induction v using Tensor.induction with
  | scalar s => simp
  | add _ _ ha hb => rw [map_add,ha,hb,map_add,smul_add]
  | cons _ _ ih =>
    rw [action_cons,action_cons,smul_lie,map_smul,smul_mul_assoc,ih,mul_smul_comm,smul_add]

lemma diag_add (x y : L) (v : Chains L) : diag (x+y) v = diag x v + diag y v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [diag_tmul,act_add,action_add,TensorProduct.add_tmul,TensorProduct.tmul_add]
    abel
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

lemma diag_smul (r : ℚ) (x : L) (v : Chains L) : diag (r • x) v = r • diag x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [diag_tmul,diag_tmul,act_smul,action_smul,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,smul_add]
  | add _ _ ha hb => rw [map_add,ha,hb,map_add,smul_add]

lemma front_sq (x : L) (v : Chains L) : front x (front x v) = 0 := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [front_tmul,front_tmul,repeat_zero,TensorProduct.zero_tmul]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]

lemma diag_front (x y : L) (v : Chains L) :
    diag x (front y v) = front ⁅x,y⁆ v + front y (diag x v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp only [front_tmul,diag_tmul,act_cons,map_add,TensorProduct.add_tmul,add_assoc]
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

lemma diag_diag (x y : L) (v : Chains L) :
    diag x (diag y v) = diag ⁅x,y⁆ v + diag y (diag x v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [diag_tmul,map_add]
    rw [act_comm x y,action_comm x y,TensorProduct.add_tmul,TensorProduct.tmul_add]
    abel
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

def step : L →ₗ[ℚ] (Chains L × Chains L) →ₗ[ℚ] (Chains L × Chains L) :=
  LinearMap.mk₂ ℚ (fun x w => (front x w.1, diag x w.1 - front x w.2))
    (by intros; simp only [front_add,diag_add,Prod.mk_add_mk,Prod.mk.injEq,true_and]; abel)
    (by intros; simp [front_smul,diag_smul,smul_sub])
    (by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,Prod.mk.injEq,true_and]; abel)
    (by intros; simp [smul_sub])

lemma step_sq (x : L) (v : Chains L × Chains L) : step x (step x v) = 0 := by
  change (front x (front x v.1),diag x (front x v.1) -
    front x (diag x v.1 - front x v.2)) = 0
  have e : front (0 : L) v.1 = 0 := by
    have h := front_add (0 : L) 0 v.1
    rw [zero_add] at h
    exact (add_eq_left.mp h.symm)
  rw [front_sq,diag_front,lie_self,e,zero_add,map_sub,front_sq,sub_zero,sub_self]
  rfl

def start : T L →ₗ[ℚ] Chains L × Chains L where
  toFun v := (1 ⊗ₜ[ℚ] v,0)
  map_add' := by intros; simp [TensorProduct.tmul_add]
  map_smul' := by intros; simp [TensorProduct.tmul_smul]

def walk : E L →ₗ[ℚ] T L →ₗ[ℚ] Chains L × Chains L :=
  ((CliffordAlgebra.foldr 0 step (by intro x v; rw [step_sq]; simp)) ∘ₗ start).flip

lemma walk_cons (x : L) (u : E L) (v : T L) :
    walk (ι ℚ x * u) v = step x (walk u v) := by
  unfold walk
  rw [LinearMap.flip_apply,LinearMap.comp_apply,CliffordAlgebra.foldr_mul,
    CliffordAlgebra.foldr_ι]; rfl

lemma walk_scalar (r : ℚ) (v : T L) : walk (algebraMap ℚ _ r) v = r • start v := by
  unfold walk
  rw [LinearMap.flip_apply,LinearMap.comp_apply,CliffordAlgebra.foldr_algebraMap]

lemma walk_first (u : E L) (v : T L) : (walk u v).1 = u ⊗ₜ[ℚ] v := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [walk_scalar,Prod.smul_fst,Algebra.algebraMap_eq_smul_one,← TensorProduct.smul_tmul']
    rfl
  | add _ _ ha hb =>
    rw [map_add,LinearMap.add_apply,Prod.fst_add,ha,hb,TensorProduct.add_tmul]
  | ι_mul u x ih =>
    rw [walk_cons]
    change front x (walk u v).1 = _
    rw [ih,front_tmul]

def boundary : Chains L →ₗ[ℚ] Chains L :=
  LinearMap.snd ℚ _ _ ∘ₗ TensorProduct.lift walk

lemma boundary_pair (u : E L) (v : T L) :
    boundary (u ⊗ₜ[ℚ] v) = (walk u v).2 := by rw [boundary,LinearMap.comp_apply,TensorProduct.lift.tmul]; rfl

lemma boundary_scalar (r : ℚ) (v : T L) :
    boundary (algebraMap ℚ _ r ⊗ₜ[ℚ] v) = 0 := by
  rw [boundary_pair,walk_scalar,Prod.smul_snd]
  exact smul_zero _

lemma boundary_cons (x : L) (u : E L) (v : T L) :
    boundary ((ι ℚ x * u) ⊗ₜ[ℚ] v) =
      diag x (u ⊗ₜ[ℚ] v) - front x (boundary (u ⊗ₜ[ℚ] v)) := by
  rw [boundary_pair,walk_cons,boundary_pair]
  change diag x (walk u v).1 - front x (walk u v).2 = _
  rw [walk_first]

end
end HaefligerThurston.WeightedCE.Tensor
