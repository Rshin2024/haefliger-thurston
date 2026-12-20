import InterpFull
import InterpWordsStatic
import InterpWordsGL
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic

/-!
# Orthogonal projection onto a subspace of matrix families

Use the sum of Frobenius forms, avoiding irreducible decompositions and
algebraic closure. For a transpose-closed subspace closed under multiplication,
the projection of the identity fixes all its elements on the left.
-/

noncomputable section
namespace HaefligerThurston.Interpolation
open Matrix
variable {n B : Type} [Fintype n] [Fintype B]

abbrev Arrays (B n : Type) := B → Matrix n n ℝ

def fpair (X Y : Arrays B n) := ∑ b, (X b * (Y b)ᵀ).trace

lemma fpair_l (X Y Z : Arrays B n) :
    fpair (X+Y) Z = fpair X Z + fpair Y Z := by
  simp only [fpair,Pi.add_apply,add_mul,trace_add,Finset.sum_add_distrib]

lemma fpair_r (X Y Z : Arrays B n) :
    fpair X (Y+Z) = fpair X Y + fpair X Z := by
  simp only [fpair,Pi.add_apply,transpose_add,mul_add,trace_add,Finset.sum_add_distrib]

lemma fpair_ls (t : ℝ) (X Z : Arrays B n) : fpair (t • X) Z = t • fpair X Z := by
  simp only [fpair,Pi.smul_apply,smul_mul_assoc,trace_smul,Finset.smul_sum]

lemma fpair_rs (t : ℝ) (X Y : Arrays B n) : fpair X (t • Y) = t • fpair X Y := by
  simp only [fpair,Pi.smul_apply,transpose_smul,mul_smul_comm,trace_smul,Finset.smul_sum]

lemma fpair_eq (X : Arrays B n) (h : fpair X X = 0) : X = 0 := by
  have base (b : B) (i : n) : 0 ≤ ∑ j, X b i j * X b i j :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have base' (b : B) : 0 ≤ ∑ i, ∑ j, X b i j * X b i j :=
    Finset.sum_nonneg fun i _ => base b i
  simp only [fpair,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply] at h
  funext b
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => base' b)).mp h b (Finset.mem_univ b)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => base b i)).mp h1 i (Finset.mem_univ i)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
     mul_self_nonneg (X b i j))).mp h2 j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp h3

def fdual (U : Submodule ℝ (Arrays B n)) : Arrays B n →ₗ[ℝ] Module.Dual ℝ U where
  toFun x := {
    toFun := fun y => fpair x y
    map_add' := fun y z => fpair_r x y z
    map_smul' := fun c y => fpair_rs c x y }
  map_add' x y := by ext z; exact fpair_l x y z
  map_smul' c x := by ext z; exact fpair_ls c x z

variable [DecidableEq n]

set_option maxHeartbeats 600000 in
lemma project_to (U : Submodule ℝ (Arrays B n)) :
    ∃ P ∈ U, ∀ Y ∈ U, fpair (1-P) Y = 0 := by
  let H : U →ₗ[ℝ] Module.Dual ℝ U := (fdual U).comp U.subtype
  have hinj : Function.Injective H := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have e : H x x = 0 := by rw [hx]; rfl
    apply Subtype.ext
    change x.val = 0
    apply fpair_eq
    exact e
  have hsur : Function.Surjective H :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Subspace.dual_finrank_eq : Module.finrank ℝ (Module.Dual ℝ U) = Module.finrank ℝ U).symm)).mp hinj
  obtain ⟨p,he⟩ := hsur (fdual U 1)
  refine ⟨p,p.property,?_⟩
  intro y hy
  change (fdual U (1-p.val)) ⟨y,hy⟩ = 0
  rw [map_sub, ←he]
  change (fdual U p.val - fdual U p.val) _ = 0
  simp

omit [DecidableEq n] in
lemma fpair_product (R D : Arrays B n) :
    fpair R ((R*D) * (fun b => (D b)ᵀ)) = fpair (R*D) (R*D) := by
  simp only [fpair,Pi.mul_apply,transpose_mul,transpose_transpose,mul_assoc]

theorem left_identity (U : Submodule ℝ (Arrays B n))
    (mul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) :
    ∃ P ∈ U, ∀ D ∈ U, (fun b => (D b)ᵀ) ∈ U → P * D = D := by
  obtain ⟨P,hP,h⟩ := project_to U
  refine ⟨P,hP,?_⟩
  intro D hd ht
  have hr : (1-P)*D ∈ U := by
    rw [sub_mul,one_mul]; exact U.sub_mem hd (mul _ hP _ hd)
  have h0 := h _ (mul _ hr _ ht)
  rw [fpair_product] at h0
  have e := fpair_eq _ h0
  rw [sub_mul,one_mul,sub_eq_zero] at e
  exact e.symm

end HaefligerThurston.Interpolation
