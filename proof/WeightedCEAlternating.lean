import WeightedCETensor
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The alternating section on the actual tensor algebra

Insert a new letter in all positions with alternating signs. Iteration
gives antisymmetrization with no finiteness restriction on the vector
space. Its projection is the factorial times the original wedge.
-/

namespace HaefligerThurston.WeightedCE.Tensor
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
  {I : Submodule ℚ L} {p : ℕ} {z : T L} {u : E L}

def insStep (x : L) : L →ₗ[ℚ] T L × T L →ₗ[ℚ] T L :=
  LinearMap.mk₂ ℚ (fun y w => letter x * (letter y * w.1) - letter y * w.2)
    (by intros; simp only [map_add,add_mul,mul_add]; abel)
    (by intros; simp [smul_sub])
    (by intros; simp only [Prod.fst_add,Prod.snd_add,mul_add]; abel)
    (by intros; simp [smul_sub])

def ins (x : L) := fold (insStep x) (letter x)

lemma ins_cons (x y : L) (z : T L) : ins x (letter y * z) =
    letter x * (letter y * z) - letter y * ins x z := by
  unfold ins
  rw [fold_cons]
  rfl

lemma ins_scalar (x : L) (r : ℚ) : ins x (algebraMap ℚ _ r) = r • letter x :=
  fold_scalar _ _ _

lemma ins_add (x y : L) (z : T L) : ins (x+y) z = ins x z + ins y z := by
  induction z using Tensor.induction with
  | scalar r => rw [ins_scalar,ins_scalar,ins_scalar,map_add,smul_add]
  | add _ _ ha hb => rw [map_add,ha,hb,map_add,map_add]; abel
  | cons _ _ ih =>
    rw [ins_cons,ins_cons,ins_cons,map_add,add_mul,ih,mul_add]
    abel

lemma ins_smul (r : ℚ) (x : L) (z : T L) : ins (r • x) z = r • ins x z := by
  induction z using Tensor.induction with
  | scalar s => rw [ins_scalar,ins_scalar,map_smul,smul_comm]
  | add _ _ ha hb => rw [map_add,ha,hb,map_add,smul_add]
  | cons _ _ ih =>
    rw [ins_cons,ins_cons,map_smul,smul_mul_assoc,ih,mul_smul_comm,smul_sub]

def insertOp : L →ₗ[ℚ] T L →ₗ[ℚ] T L where
  toFun := ins
  map_add' x y := LinearMap.ext (ins_add x y)
  map_smul' r x := LinearMap.ext (ins_smul r x)

lemma ins_sq (x : L) (z : T L) : ins x (ins x z) = 0 := by
  induction z using Tensor.induction with
  | scalar r =>
    have e : ins x (letter x) = 0 := by
      have h : ins x 1 = letter x := fold_one _ _
      simpa [h] using ins_cons x x 1
    rw [ins_scalar,map_smul,e,smul_zero]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | cons y v ih =>
    rw [ins_cons,map_sub,ins_cons,ins_cons x y (ins x v),ih,mul_zero,sub_zero,ins_cons,mul_sub]
    abel

def alt : E L →ₗ[ℚ] T L :=
  CliffordAlgebra.foldr 0 insertOp (by intro x w; change ins x (ins x w) = _; rw [ins_sq]; simp) 1

lemma alt_scalar (r : ℚ) : alt (algebraMap ℚ (E L) r) = algebraMap ℚ (T L) r := by
  unfold alt
  rw [CliffordAlgebra.foldr_algebraMap,Algebra.algebraMap_eq_smul_one]

lemma alt_cons (x : L) (z : E L) : alt (ι ℚ x * z) = ins x (alt z) := by
  unfold alt; rw [CliffordAlgebra.foldr_mul,CliffordAlgebra.foldr_ι]; rfl

lemma ins_mem {x : L} (hx : x ∈ I) (hz : z ∈ power I p) : ins x z ∈ power I (p+1) := by
  induction hz using power_induction with
  | scalar r =>
    rw [ins_scalar,power,pow_one]
    exact Submodule.smul_mem _ r (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ y _ hy hw ih =>
    rw [ins_cons]
    exact Submodule.sub_mem _ (tensor_cons hx (tensor_cons hy hw)) (tensor_cons hy ih)

lemma alt_mem (hu : u ∈ W I p) : alt u ∈ power I p := by
  induction hu using W_induction with
  | scalar r => rw [alt_scalar,power,pow_zero]; exact Submodule.algebraMap_mem _
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ _ _ hx _ ih => rw [alt_cons]; exact ins_mem hx ih

def project : T L →ₐ[ℚ] E L := TensorAlgebra.lift ℚ (ι ℚ)

lemma project_letter (x : L) : project (letter x) = ι ℚ x := TensorAlgebra.lift_ι_apply _ _

lemma project_mem (hz : z ∈ power I p) : project z ∈ W I p := by
  induction hz using power_induction with
  | scalar r => rw [AlgHom.commutes]; exact scalar_mem r
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ _ _ hx _ ih => rw [map_mul,project_letter]; exact cons_mem hx ih

lemma project_ins (x : L) (hz : z ∈ power I p) :
    project (ins x z) = (p+1 : ℕ) • (ι ℚ x * project z) := by
  induction hz using power_induction with
  | scalar r =>
    rw [ins_scalar,map_smul,project_letter,AlgHom.commutes,← Algebra.commutes,
      ← Algebra.smul_def,Nat.zero_add,one_smul]
  | add _ _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,mul_add,smul_add]
  | cons p y v _ _ ih =>
    rw [ins_cons,map_sub,map_mul,map_mul,map_mul,ih,project_letter,project_letter,
      mul_smul_comm,swap_neg y x,smul_neg,sub_neg_eq_add,add_comm,← succ_nsmul]

theorem project_alt (hu : u ∈ W I p) : project (alt u) = p.factorial • u := by
  induction hu using W_induction with
  | scalar r => rw [alt_scalar,AlgHom.commutes,Nat.factorial_zero,one_smul]
  | add _ _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,smul_add]
  | cons p x v _ hv ih =>
    rw [alt_cons,project_ins x (alt_mem hv),ih,mul_smul_comm,← mul_smul,Nat.factorial_succ]

def sectionAt (p : ℕ) : E L →ₗ[ℚ] T L := (p.factorial : ℚ)⁻¹ • alt

lemma section_mem (hu : u ∈ W I p) : sectionAt p u ∈ power I p :=
  Submodule.smul_mem _ _ (alt_mem hu)

theorem project_section (hu : u ∈ W I p) : project (sectionAt p u) = u := by
  rw [sectionAt,LinearMap.smul_apply,map_smul,project_alt hu,← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero p)]

end
end HaefligerThurston.WeightedCE.Tensor
