import KoszulHomotopy

/-! Reduction through a lower-order perturbation of the translation
differential. A filtration can refine the weight by any finite number
of lower-order comparisons, for instance the number of isotropy slots. -/
noncomputable section
namespace HaefligerThurston.Koszul
open TensorProduct ExteriorAlgebra
variable {R L I W : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [DecidableEq I] [Fintype I] [AddCommGroup W] [Module R W]

abbrev Complex (R L I W : Type) [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup W] [Module R W] := Terms R L I ⊗[R] W

namespace Coordinates
variable (C : Coordinates R L I) (W : Type) [AddCommGroup W] [Module R W]

def D : Module.End R (Complex R L I W) := TensorProduct.map C.d LinearMap.id
def H : Module.End R (Complex R L I W) := TensorProduct.map C.h LinearMap.id

def layer (w : ℕ) := Submodule.span R {x : Complex R L I W | ∃ z ∈ C.weight w, ∃ v : W,
  z ⊗ₜ[R] v = x}

variable {W}
lemma layer_formula {w : ℕ} {x : Complex R L I W} (hx : x ∈ C.layer W w) :
    C.D W (C.H W x) + C.H W (C.D W x) = w • x := by
  induction hx using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,v,rfl⟩ := hz
    simp only [D,H,map_tmul,LinearMap.id_apply,←add_tmul,C.on_weight hz,
      ← Nat.cast_smul_eq_nsmul R,smul_tmul']
  | zero => simp
  | add x y _ _ hx hy =>
    rw [← Nat.cast_smul_eq_nsmul R,smul_add, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    simp only [map_add,←hx,←hy];abel
  | smul t x _ hx =>
    rw [map_smul,map_smul,map_smul,map_smul,←smul_add,hx,smul_comm]
end Coordinates

structure Filtered (R W : Type) [CommRing R] [AddCommGroup W] [Module R W] where
  D : Module.End R W
  H : Module.End R W
  layer : ℕ → Submodule R W
  euler : ∀ w x, x ∈ layer w → D (H x) + H (D x) = w • x
  d : Module.End R W
  square : ∀ x, d (d x) = 0
  F : ℕ → Submodule R W
  weight : ℕ → ℕ
  positive : ∀ n, 0 < weight n
  project : ∀ n, ∀ x ∈ F (n+1), ∃ z ∈ layer (weight n), x-z ∈ F n
  order : ∀ n, ∀ x ∈ F (n+1), d x - D x ∈ F n
  stable : ∀ n, ∀ x ∈ F n, D x ∈ F n
  raise : ∀ n, ∀ x ∈ F n, H x ∈ F n

namespace Filtered
variable (A : Filtered R W)

lemma residual (n : ℕ) {x : W} (hx : x ∈ A.F (n+1)) :
    A.d (A.H x) + A.H (A.d x) - A.weight n • x ∈ A.F n := by
  obtain ⟨z,hz,h⟩ := A.project n x hx
  have h1 := A.order n _ (A.raise (n+1) _ hx)
  have h2 := A.raise n _ (A.order n _ hx)
  have h3 := A.stable n _ (A.raise n _ h)
  have h4 := A.raise n _ (A.stable n _ h)
  have h5 := (A.F n).smul_mem (A.weight n : R) h
  rw [Nat.cast_smul_eq_nsmul] at h5
  have e := (A.F n).sub_mem ((A.F n).add_mem ((A.F n).add_mem h1 h2)
    ((A.F n).add_mem h3 h4)) h5
  simp only [map_sub,smul_sub] at e
  rw [show A.weight n • z = _ from (A.euler _ _ hz).symm] at e
  convert e using 1
  abel

/-- The zero layer surjects on homology, without any convergence
or completion assumption. Each proof uses finitely many reductions. -/
theorem descend [Algebra ℚ R] (n : ℕ) {x : W} (hx : x ∈ A.F n)
    (hc : A.d x = 0) : ∃ y, x - A.d y ∈ A.F 0 := by
  induction n generalizing x with
  | zero => exact ⟨0,by simpa using hx⟩
  | succ n ih =>
    let a := A.weight n
    let b := algebraMap ℚ R (a:ℚ)⁻¹
    let u := b • A.H x
    have unit : b * (a:R) = 1 := by
      have h0 : (a:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A.positive n).ne'
      unfold b
      rw [←map_natCast (algebraMap ℚ R),←map_mul, inv_mul_cancel₀ h0,map_one]
    have small : x - A.d u ∈ A.F n := by
      have e := A.residual n hx
      rw [hc,map_zero,add_zero, ← Nat.cast_smul_eq_nsmul R] at e
      have h := (A.F n).smul_mem b ((A.F n).neg_mem e)
      rw [neg_sub,smul_sub,smul_smul,unit,one_smul,←map_smul] at h
      exact h
    obtain ⟨y,h⟩ := ih small (by rw [map_sub,hc,A.square,sub_zero])
    exact ⟨u+y,by rwa [map_add,←sub_sub]⟩

end Filtered
end HaefligerThurston.Koszul
