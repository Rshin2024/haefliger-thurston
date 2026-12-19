import WeightedCEFree
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Base change over a possibly noncommutative operator ring

R acts on A on the left and Rᵐᵒᵖ acts on B on the left.
In the application R is the opposite of the Weyl–Laurent ring.
First tensor over ℚ and impose only the actual operator balancing
relations. In particular slots of B are not balanced against one another.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

open scoped TensorProduct

variable (R A B : Type) [Ring R] [AddCommGroup A] [Module R A] [Module ℚ A]
  [AddCommGroup B] [Module Rᵐᵒᵖ B] [Module ℚ B]

def relations : Submodule ℚ (A ⊗[ℚ] B) :=
  Submodule.span ℚ { t | ∃ (r : R) (x : A) (y : B),
     t = ((r • x) ⊗ₜ[ℚ] y) - (x ⊗ₜ[ℚ] ((MulOpposite.op r) • y)) }

abbrev Bal := (A ⊗[ℚ] B) ⧸ relations R A B

namespace Bal

variable {A B}

def pair (x : A) (y : B) : Bal R A B := (relations R A B).mkQ (x ⊗ₜ[ℚ] y)

lemma balance (r : R) (x : A) (y : B) : pair R (r • x) y = pair R x (MulOpposite.op r • y) := by
  unfold pair
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨r,x,y,rfl⟩

lemma pair_add (x x' : A) (y : B) : pair R (x+x') y = pair R x y + pair R x' y := by
  rw [pair,pair,pair,TensorProduct.add_tmul,map_add]

@[simp] lemma pair_zero (y : B) : pair R (0 : A) y = 0 := by simp [pair]

variable {R} (B)

def extend (f : A →ₗ[R] A) : Bal R A B →ₗ[ℚ] Bal R A B :=
  (relations R A B).mapQ (relations R A B)
    (TensorProduct.map f.toAddMonoidHom.toRatLinearMap LinearMap.id) (by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,x,y,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
      change ((f (r • x)) ⊗ₜ[ℚ] y) - (f x ⊗ₜ[ℚ] (MulOpposite.op r • y)) ∈ relations R A B
      rw [map_smul]
      exact Submodule.subset_span ⟨r,f x,y,rfl⟩)

@[simp] lemma extend_pair (f : A →ₗ[R] A) (x : A) (y : B) :
    extend B f (pair R x y) = pair R (f x) y := by
  change (relations R A B).mkQ
    (TensorProduct.map f.toAddMonoidHom.toRatLinearMap LinearMap.id (x ⊗ₜ[ℚ] y)) = _
  rw [TensorProduct.map_tmul]
  rfl

end Bal

namespace Row
variable {R A} {ι : Type} (C : Row R A ι)

def layer (p : ℕ) : Submodule ℚ (Bal R A B) :=
  Submodule.span ℚ {z | ∃ x ∈ C.col p, ∃ y : B, z = Bal.pair R x y}

variable {B} {p n : ℕ} {h : A →ₗ[R] A} {z : Bal R A B}

lemma layer_pair {x : A} (hx : x ∈ C.col p) (y : B) : Bal.pair R x y ∈ C.layer B p :=
  Submodule.subset_span ⟨x,hx,y,rfl⟩

lemma extend_raises (hr : C.Raises h) (hz : z ∈ C.layer B p) :
    Bal.extend B h z ∈ C.layer B (p+1) := by
  refine show z ∈ (C.layer B (p+1)).comap (Bal.extend B h) from Submodule.span_le.mpr ?_ hz
  rintro _ ⟨x,hx,y,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,Bal.extend_pair]
  exact C.layer_pair (C.raises_col hr hx) y

theorem extend_contracts (hc : C.Contracts h n) (hp : p < n) (hz : z ∈ C.layer B p) :
    Bal.extend B C.D (Bal.extend B h z) + Bal.extend B h (Bal.extend B C.D z) = z := by
  let D := Bal.extend B C.D
  let H := Bal.extend B h
  let T := D ∘ₗ H + H ∘ₗ D - LinearMap.id
  suffices z ∈ LinearMap.ker T from sub_eq_zero.mp this
  refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨x,hx,y,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  simp only [T,D,H,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,
    Bal.extend_pair,← Bal.pair_add,hc p hp x hx,sub_self]

end Row
end
end HaefligerThurston.WeightedCE
