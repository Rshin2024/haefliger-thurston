import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.Tactic.Abel

/-!
# Rational Chevalley–Eilenberg chains of an arbitrary Lie algebra

Use the genuine exterior algebra.  Folding linear maps through its universal
property proves that all recursive formulas descend to alternating tensors.
The sign convention is d(x ∧ y) = [x,y].
-/

namespace HaefligerThurston.WeightedCE

noncomputable section

open ExteriorAlgebra

abbrev E (L : Type) [AddCommGroup L] [Module ℚ L] := ExteriorAlgebra ℚ L

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]

def derivStep (a : L) : L →ₗ[ℚ] E L × E L →ₗ[ℚ] E L where
  toFun x :=
    { toFun := fun z => ι ℚ ⁅a,x⁆ * z.1 + ι ℚ x * z.2
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel
      map_smul' := by intros; simp [smul_add] }
  map_add' := by intros; apply LinearMap.ext; intro z; simp only [LinearMap.coe_mk,AddHom.coe_mk,lie_add,map_add,add_mul,LinearMap.add_apply]; abel
  map_smul' := by intros; apply LinearMap.ext; intro z; simp [lie_smul,smul_add]

lemma swap (x y : L) (z : E L) : ι ℚ x * (ι ℚ y * z) + ι ℚ y * (ι ℚ x * z) = 0 := by
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ι_add_mul_swap, zero_mul]

lemma repeat_zero (x : L) (z : E L) : ι ℚ x * (ι ℚ x * z) = 0 := by
  rw [← mul_assoc, ι_sq_zero, zero_mul]

def act (a : L) : E L →ₗ[ℚ] E L :=
  CliffordAlgebra.foldr' 0 (derivStep a) (by
    intro x z w
    change ι ℚ ⁅a,x⁆ * (ι ℚ x * z) + ι ℚ x * (ι ℚ ⁅a,x⁆ * z + ι ℚ x * w) = _
    rw [mul_add, repeat_zero, add_zero, swap]
    simp) 0

@[simp] lemma act_scalar (a : L) (r : ℚ) : act a (algebraMap ℚ (E L) r) = 0 := by
  unfold act
  rw [CliffordAlgebra.foldr'_algebraMap,smul_zero]

@[simp] lemma act_one (a : L) : act a (1 : E L) = 0 := by
  simpa using act_scalar a 1

lemma act_cons (a x : L) (z : E L) : act a (ι ℚ x * z) =
    ι ℚ ⁅a,x⁆ * z + ι ℚ x * act a z := by
  unfold act
  exact CliffordAlgebra.foldr'_ι_mul _ _ _ _ _ _

@[simp] lemma act_single (a x : L) : act a (ι ℚ x) = ι ℚ ⁅a,x⁆ := by
  simpa using act_cons a x 1

lemma act_add (a b : L) (z : E L) : act (a+b) z = act a z + act b z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; abel
  | ι_mul z x ih => rw [act_cons,act_cons,act_cons,add_lie,map_add,add_mul,ih,mul_add]; abel

lemma act_smul (a : L) (r : ℚ) (z : E L) : act (r • a) z = r • act a z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add]
  | ι_mul z x ih =>
    rw [act_cons,act_cons,smul_lie,map_smul,smul_mul_assoc,ih,mul_smul_comm,smul_add]

def boundaryStep : L →ₗ[ℚ] E L × E L →ₗ[ℚ] E L where
  toFun x :=
    { toFun := fun z => act x z.1 - ι ℚ x * z.2
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]; abel
      map_smul' := by intros; simp [smul_sub] }
  map_add' := by intros; apply LinearMap.ext; intro z; simp only [LinearMap.coe_mk,AddHom.coe_mk,act_add,map_add,add_mul,LinearMap.add_apply]; abel
  map_smul' := by intros; apply LinearMap.ext; intro z; simp [act_smul,smul_sub]

def d : E L →ₗ[ℚ] E L :=
  CliffordAlgebra.foldr' 0 boundaryStep (by
    intro x z w
    change act x (ι ℚ x * z) - ι ℚ x * (act x z - ι ℚ x * w) = _
    rw [act_cons, lie_self, map_zero, zero_mul, zero_add, mul_sub, repeat_zero, sub_zero, sub_self]
    simp) 0

@[simp] lemma d_scalar (r : ℚ) : d (algebraMap ℚ (E L) r) = 0 := by
  unfold d
  rw [CliffordAlgebra.foldr'_algebraMap,smul_zero]

@[simp] lemma d_one : d (1 : E L) = 0 := by simpa using (d_scalar (L := L) 1)

lemma d_cons (x : L) (z : E L) : d (ι ℚ x * z) = act x z - ι ℚ x * d z := by
  unfold d
  exact CliffordAlgebra.foldr'_ι_mul _ _ _ _ _ _

@[simp] lemma d_single (x : L) : d (ι ℚ x) = 0 := by simpa using d_cons x 1

@[simp] lemma d_pair (x y : L) : d (ι ℚ x * ι ℚ y) = ι ℚ ⁅x,y⁆ := by simp [d_cons]

lemma act_comm (x y : L) (z : E L) :
    act x (act y z) = act ⁅x,y⁆ z + act y (act x z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | ι_mul z a ih =>
    simp only [act_cons,map_add,ih,mul_add]
    rw [leibniz_lie x y a,map_add,add_mul]
    abel

lemma d_act (x : L) (z : E L) : d (act x z) = act x (d z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | ι_mul z y ih =>
    rw [act_cons,map_add,d_cons,d_cons,ih,d_cons,map_sub,act_cons,act_comm x y]
    abel

@[simp] theorem d_sq (z : E L) : d (d z) = 0 := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | ι_mul z y ih => rw [d_cons,map_sub,d_act,d_cons,ih,mul_zero,sub_zero,sub_self]

lemma act_mul (x : L) (u v : E L) : act x (u * v) = act x u * v + u * act x v := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r => rw [act_scalar,zero_mul,zero_add,← Algebra.smul_def,map_smul,Algebra.smul_def]
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,add_mul,add_mul]; abel
  | ι_mul u y ih => rw [mul_assoc,act_cons,ih,act_cons,add_mul,mul_assoc,mul_assoc,mul_assoc,mul_add,add_assoc]

end
end HaefligerThurston.WeightedCE
