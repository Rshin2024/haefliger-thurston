import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Abel

/-!
# Chevalley–Eilenberg chains with arbitrary coefficients

This extends the fold construction of WeightedCE and WeightedCEModule
from rational tensor coefficients to an arbitrary commutative base and
a Lie module. The carrier is the genuine exterior algebra tensored with
the module. Front insertion has Cartan sign +1.
-/

noncomputable section
namespace HaefligerThurston.Pinned.CE
open ExteriorAlgebra
open scoped TensorProduct

variable {A L V : Type} [CommRing A] [LieRing L] [LieAlgebra A L]

abbrev E (A L : Type) [CommRing A] [AddCommGroup L] [Module A L] := ExteriorAlgebra A L

def derivStep (a : L) : L →ₗ[A] E A L × E A L →ₗ[A] E A L where
  toFun x :=
    { toFun := fun z => ι A ⁅a,x⁆ * z.1 + ι A x * z.2
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel
      map_smul' := by intros; simp [smul_add] }
  map_add' := by intros; apply LinearMap.ext; intro z; simp only [LinearMap.coe_mk,AddHom.coe_mk,lie_add,map_add,add_mul,LinearMap.add_apply]; abel
  map_smul' := by intros; apply LinearMap.ext; intro z; simp [lie_smul,smul_add]

lemma swap (x y : L) (z : E A L) : ι A x * (ι A y * z) + ι A y * (ι A x * z) = 0 := by
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ι_add_mul_swap, zero_mul]

lemma repeat_zero (x : L) (z : E A L) : ι A x * (ι A x * z) = 0 := by
  rw [← mul_assoc, ι_sq_zero, zero_mul]

def act (a : L) : E A L →ₗ[A] E A L :=
  CliffordAlgebra.foldr' 0 (derivStep a) (by
    intro x z w
    change ι A ⁅a,x⁆ * (ι A x * z) + ι A x * (ι A ⁅a,x⁆ * z + ι A x * w) = _
    rw [mul_add, repeat_zero, add_zero, swap]
    simp) 0

@[simp] lemma act_scalar (a : L) (r : A) : act a (algebraMap A (E A L) r) = 0 := by
  unfold act
  rw [CliffordAlgebra.foldr'_algebraMap,smul_zero]

@[simp] lemma act_one (a : L) : act a (1 : E A L) = 0 := by
  simpa using act_scalar a (1:A)

lemma act_cons (a x : L) (z : E A L) : act a (ι A x * z) =
    ι A ⁅a,x⁆ * z + ι A x * act a z := by
  unfold act
  exact CliffordAlgebra.foldr'_ι_mul _ _ _ _ _ _

@[simp] lemma act_single (a x : L) : act a (ι A x) = ι A ⁅a,x⁆ := by
  simpa using act_cons a x 1

lemma act_add (a b : L) (z : E A L) : act (a+b) z = act a z + act b z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; abel
  | ι_mul z x ih => rw [act_cons,act_cons,act_cons,add_lie,map_add,add_mul,ih,mul_add]; abel

lemma act_smul (a : L) (r : A) (z : E A L) : act (r • a) z = r • act a z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add]
  | ι_mul z x ih =>
    rw [act_cons,act_cons,smul_lie,map_smul,smul_mul_assoc,ih,mul_smul_comm,smul_add]

lemma act_comm (x y : L) (z : E A L) :
    act x (act y z) = act ⁅x,y⁆ z + act y (act x z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | ι_mul z a ih =>
    simp only [act_cons,map_add,ih,mul_add]
    rw [leibniz_lie x y a,map_add,add_mul]
    abel


variable [AddCommGroup V] [Module A V] [LieRingModule L V] [LieModule A L V]

abbrev Chains (A L V : Type) [CommRing A] [AddCommGroup L] [Module A L]
    [AddCommGroup V] [Module A V] := E A L ⊗[A] V

def action (A : Type) [CommRing A] [LieAlgebra A L] [Module A V]
    [LieModule A L V] (x : L) : V →ₗ[A] V where
  toFun v := ⁅x,v⁆
  map_add' _ _ := lie_add _ _ _
  map_smul' _ _ := lie_smul _ _ _

lemma action_add (x y : L) (v : V) : action A (x+y) v = action A x v + action A y v :=
  add_lie x y v

lemma action_smul (r : A) (x : L) (v : V) : action A (r • x) v = r • action A x v :=
  smul_lie r x v

lemma action_comm (x y : L) (v : V) :
    action A x (action A y v) = action A ⁅x,y⁆ v + action A y (action A x v) :=
  leibniz_lie _ _ _

def front (x : L) : Chains A L V →ₗ[A] Chains A L V :=
  TensorProduct.map (LinearMap.mulLeft A (ι A x)) LinearMap.id

def diag (x : L) : Chains A L V →ₗ[A] Chains A L V :=
  TensorProduct.map (act x) LinearMap.id + TensorProduct.map LinearMap.id (action A x)

omit [LieRingModule L V] [LieModule A L V] in
lemma front_tmul (x : L) (u : E A L) (v : V) :
    front x (u ⊗ₜ[A] v) = (ι A x * u) ⊗ₜ[A] v := by
  rw [front,TensorProduct.map_tmul]; rfl

lemma diag_tmul (x : L) (u : E A L) (v : V) :
    diag x (u ⊗ₜ[A] v) = (act x u) ⊗ₜ[A] v + u ⊗ₜ[A] (action A x v) := by
  rw [diag,LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul]; rfl

omit [LieRingModule L V] [LieModule A L V] in
lemma front_add (x y : L) (v : Chains A L V) : front (x+y) v = front x v + front y v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp only [front_tmul,map_add,add_mul,TensorProduct.add_tmul]
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

omit [LieRingModule L V] [LieModule A L V] in
lemma front_smul (r : A) (x : L) (v : Chains A L V) : front (r • x) v = r • front x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [front_tmul,front_tmul,map_smul,smul_mul_assoc,TensorProduct.smul_tmul']
  | add _ _ ha hb => rw [map_add,ha,hb,map_add,smul_add]

lemma diag_add (x y : L) (v : Chains A L V) : diag (x+y) v = diag x v + diag y v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [diag_tmul,act_add,action_add,TensorProduct.add_tmul,TensorProduct.tmul_add]
    abel
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

lemma diag_smul (r : A) (x : L) (v : Chains A L V) : diag (r • x) v = r • diag x v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [diag_tmul,diag_tmul,act_smul,action_smul,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,smul_add]
  | add _ _ ha hb => rw [map_add,ha,hb,map_add,smul_add]

omit [LieRingModule L V] [LieModule A L V] in
lemma front_sq (x : L) (v : Chains A L V) : front x (front x v) = 0 := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [front_tmul,front_tmul,repeat_zero,TensorProduct.zero_tmul]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]

lemma diag_front (x y : L) (v : Chains A L V) :
    diag x (front y v) = front ⁅x,y⁆ v + front y (diag x v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp only [front_tmul,diag_tmul,act_cons,map_add,TensorProduct.add_tmul,add_assoc]
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

lemma diag_diag (x y : L) (v : Chains A L V) :
    diag x (diag y v) = diag ⁅x,y⁆ v + diag y (diag x v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [diag_tmul,map_add]
    rw [act_comm x y,action_comm x y,TensorProduct.add_tmul,TensorProduct.tmul_add]
    abel
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

def step : L →ₗ[A] (Chains A L V × Chains A L V) →ₗ[A] (Chains A L V × Chains A L V) :=
  LinearMap.mk₂ A (fun x w => (front x w.1, diag x w.1 - front x w.2))
    (by intros; simp only [front_add,diag_add,Prod.mk_add_mk,Prod.mk.injEq,true_and]; abel)
    (by intros; simp [front_smul,diag_smul,smul_sub])
    (by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,Prod.mk.injEq,true_and]; abel)
    (by intros; simp [smul_sub])

lemma step_sq (x : L) (v : Chains A L V × Chains A L V) : step x (step x v) = 0 := by
  change (front x (front x v.1),diag x (front x v.1) -
    front x (diag x v.1 - front x v.2)) = 0
  have e : front (0 : L) v.1 = 0 := by
    have h := front_add (0 : L) 0 v.1
    rw [zero_add] at h
    exact (add_eq_left.mp h.symm)
  rw [front_sq,diag_front,lie_self,e,zero_add,map_sub,front_sq,sub_zero,sub_self]
  rfl

def start : V →ₗ[A] Chains A L V × Chains A L V where
  toFun v := (1 ⊗ₜ[A] v,0)
  map_add' := by intros; simp [TensorProduct.tmul_add]
  map_smul' := by intros; simp [TensorProduct.tmul_smul]

def walk : E A L →ₗ[A] V →ₗ[A] Chains A L V × Chains A L V :=
  ((CliffordAlgebra.foldr 0 step (by intro x v; rw [step_sq]; simp)) ∘ₗ start).flip

lemma walk_cons (x : L) (u : E A L) (v : V) :
    walk (ι A x * u) v = step x (walk u v) := by
  unfold walk
  rw [LinearMap.flip_apply,LinearMap.comp_apply,CliffordAlgebra.foldr_mul,
    CliffordAlgebra.foldr_ι]; rfl

lemma walk_scalar (r : A) (v : V) : walk (algebraMap A (E A L) r) v = r • start v := by
  unfold walk
  rw [LinearMap.flip_apply,LinearMap.comp_apply,CliffordAlgebra.foldr_algebraMap]

lemma walk_first (u : E A L) (v : V) : (walk u v).1 = u ⊗ₜ[A] v := by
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

def boundary : Chains A L V →ₗ[A] Chains A L V :=
  LinearMap.snd A _ _ ∘ₗ TensorProduct.lift walk

lemma boundary_pair (u : E A L) (v : V) :
    boundary (u ⊗ₜ[A] v) = (walk u v).2 := by rw [boundary,LinearMap.comp_apply,TensorProduct.lift.tmul]; rfl

lemma boundary_scalar (r : A) (v : V) :
    boundary (algebraMap A (E A L) r ⊗ₜ[A] v) = 0 := by
  rw [boundary_pair,walk_scalar,Prod.smul_snd]
  exact smul_zero _

lemma boundary_cons (x : L) (u : E A L) (v : V) :
    boundary ((ι A x * u) ⊗ₜ[A] v) =
      diag x (u ⊗ₜ[A] v) - front x (boundary (u ⊗ₜ[A] v)) := by
  rw [boundary_pair,walk_cons,boundary_pair]
  change diag x (walk u v).1 - front x (walk u v).2 = _
  rw [walk_first]


lemma cartan (x : L) (z : Chains A L V) :
    boundary (front x z) = diag x z - front x (boundary z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [front_tmul,boundary_cons]
  | add _ _ h k => simp only [map_add,h,k];abel

lemma boundary_diag (x : L) (z : Chains A L V) : boundary (diag x z) = diag x (boundary z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul u v =>
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r => simp [diag_tmul,act_scalar,boundary_scalar]
    | add u w h k => simp only [TensorProduct.add_tmul,map_add,h,k]
    | ι_mul u y h =>
      rw [←front_tmul,diag_front,map_add,cartan,cartan,h,cartan,
        map_sub,diag_diag x y,diag_front]
      abel

@[simp] theorem square (z : Chains A L V) : boundary (boundary z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k,add_zero]
  | tmul u v =>
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r => rw [boundary_scalar,map_zero]
    | add u w h k => simp only [TensorProduct.add_tmul,map_add,h,k,add_zero]
    | ι_mul u y h =>
      rw [←front_tmul,cartan,map_sub,boundary_diag,cartan,h,map_zero,sub_zero,sub_self]


def changeCoeff (L : Type) [LieRing L] [LieAlgebra A L] (u : Module.End A V) :
    Module.End A (Chains A L V) := TensorProduct.map LinearMap.id u

omit [LieRingModule L V] [LieModule A L V] in
lemma changeCoeff_tmul (t : E A L) (v : V) (u : Module.End A V) :
    changeCoeff L u (t ⊗ₜ[A] v) = t ⊗ₜ[A] u v := by
  rw [changeCoeff,TensorProduct.map_tmul,LinearMap.id_apply]

lemma changeCoeff_boundary (u : Module.End A V)
    (hu : ∀ x : L, ∀ v : V, u ⁅x,v⁆ = ⁅x,u v⁆) (c : Chains A L V) :
    changeCoeff L u (boundary c) = boundary (changeCoeff L u c) := by
  have h (x : L) (v : V) : u (action A x v) = action A x (u v) := hu _ _
  have hf (x : L) (w : Chains A L V) :
      changeCoeff L u (front x w) = front x (changeCoeff L u w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add _ _ l m => simp only [map_add,l,m]
    | tmul _ _ => simp only [front_tmul,changeCoeff_tmul]
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add _ _ l m => simp only [map_add,l,m]
  | tmul t v =>
    induction t using CliffordAlgebra.left_induction with
    | algebraMap r => simp only [changeCoeff_tmul,boundary_scalar,map_zero]
    | add _ _ l m => simp only [TensorProduct.add_tmul,map_add,l,m]
    | ι_mul t x ih =>
      rw [changeCoeff_tmul,boundary_cons,boundary_cons,map_sub,hf,ih]
      simp only [changeCoeff_tmul,diag_tmul,map_add,h]

end HaefligerThurston.Pinned.CE
