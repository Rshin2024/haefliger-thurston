import HigherRealIntegerAction
import Mathlib.RingTheory.TensorProduct.Basic

/-! An elementary faithfully flat descent argument for real spans of
rational polynomial symbols. -/
noncomputable section
namespace HaefligerThurston.HigherReal.Basic
open Module MvPolynomial
open scoped TensorProduct

variable {S I : Type} [CommRing S] [Algebra ℚ S]

abbrev Extended (S : Type) [CommRing S] [Algebra ℚ S] := ℝ ⊗[ℚ] S

def inc : S →+* Extended S :=
  (Algebra.TensorProduct.includeRight (R:=ℚ) (A:=ℝ) (B:=S)).toRingHom

def back (ℓ : Dual ℚ ℝ) : Extended S →ₗ[ℚ] S :=
  (TensorProduct.lid ℚ S).toLinearMap.comp (TensorProduct.map ℓ LinearMap.id)

lemma back_smul (ℓ : Dual ℚ ℝ) (r : ℝ) (s : S) :
    back ℓ (r • inc s) = ℓ r • s := by
  change back ℓ (r • ((1:ℝ) ⊗ₜ[ℚ] s)) = _
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,back,LinearMap.comp_apply,
    TensorProduct.map_tmul,LinearMap.id_apply,LinearEquiv.coe_coe,TensorProduct.lid_tmul]

def extend (Z : Submodule ℚ (MvPolynomial I S)) : Submodule ℝ (MvPolynomial I (Extended S)) :=
  Submodule.span ℝ (map inc '' (Z : Set (MvPolynomial I S)))

lemma in_extend {Z : Submodule ℚ (MvPolynomial I S)} {p : MvPolynomial I S} (h : p ∈ Z) :
    map inc p ∈ extend Z := Submodule.subset_span ⟨p,h,rfl⟩

lemma descend (Z : Submodule ℚ (MvPolynomial I S)) (p : MvPolynomial I S)
    (h : map inc p ∈ extend Z) : p ∈ Z := by
  obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  have step (w : MvPolynomial I (Extended S)) (hw : w ∈ extend Z) (r : ℝ) :
      ∃ q ∈ Z, ∀ a, coeff a q = back ℓ (r • coeff a w) := by
    induction hw using Submodule.span_induction generalizing r with
    | mem _ h =>
      obtain ⟨v,hv,rfl⟩ := h
      exact ⟨ℓ r • v,Z.smul_mem _ hv,fun a => by rw [coeff_smul,coeff_map,back_smul]⟩
    | zero => exact ⟨0,Z.zero_mem,fun a => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨v,hv,ev⟩ := hx r
      obtain ⟨u,hu,eu⟩ := hy r
      exact ⟨v+u,Z.add_mem hv hu,fun a => by rw [coeff_add,ev,eu,coeff_add,smul_add,map_add]⟩
    | smul t w _ ih =>
      obtain ⟨u,hu,he⟩ := ih (r*t)
      exact ⟨u,hu,fun a => by rw [coeff_smul,smul_smul,he]⟩
  obtain ⟨q,hq,e⟩ := step _ h 1
  have he : q=p := by
    apply MvPolynomial.ext
    intro a
    rw [e,coeff_map,back_smul,hℓ,one_smul]
  exact he ▸ hq

lemma lift_law (Z B : Submodule ℚ (MvPolynomial I S))
    (T : End ℝ (MvPolynomial I (Extended S)))
    (ht : ∀ v ∈ Z, T (map inc v) ∈ extend B) :
    ∀ w ∈ extend Z, T w ∈ extend B := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem _ h => obtain ⟨v,hv,rfl⟩ := h;exact ht v hv
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul];exact Submodule.smul_mem _ r h

variable {R J : Type} [Fintype J] [DecidableEq R] {i k : ℕ}
    (slot : J → Fin k) (z : Fin i → S) (Z B : Submodule ℚ (Full R J S i k))

structure Conditions : Prop where
  chain : B ≤ Z
  coord_cyc : ∀ a c, ∀ v ∈ Z, coord a c v ∈ Z
  coord_bnd : ∀ a c, ∀ v ∈ B, coord a c v ∈ B
  deriv_cyc : ∀ a c, ∀ v ∈ Z, deriv slot a c v ∈ Z
  deriv_bnd : ∀ a c, ∀ v ∈ B, deriv slot a c v ∈ B
  cartan : ∀ v ∈ Z, ∀ a b e, theta z a b e v +
    (∑ c, deriv slot b c (coord a c v)) ∈ B

namespace Conditions
variable {slot z Z B} [Fintype R]

lemma real (H : Conditions slot z Z B) :
    Ambient.Conditions slot (inc ∘ z) (extend Z) (extend B) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact Submodule.span_mono (Set.image_mono H.chain)
  · intro a c
    exact fun v hv => lift_law Z Z (Ambient.coord a c) (fun x hx =>
      by have h := in_extend (H.coord_cyc a c x hx);rw [map_coord] at h;exact h) v hv
  · intro a c
    exact fun v hv => lift_law B B (Ambient.coord a c) (fun x hx =>
      by have h := in_extend (H.coord_bnd a c x hx);rw [map_coord] at h;exact h) v hv
  · intro a c
    exact fun v hv => lift_law Z Z (Ambient.deriv slot a c) (fun x hx =>
      by have h := in_extend (H.deriv_cyc a c x hx);rw [map_deriv] at h;exact h) v hv
  · intro a c
    exact fun v hv => lift_law B B (Ambient.deriv slot a c) (fun x hx =>
      by have h := in_extend (H.deriv_bnd a c x hx);rw [map_deriv] at h;exact h) v hv
  · intro v hv a b e
    let T := Ambient.theta (J:=J) (k:=k) (inc ∘ z) a b e +
      ∑ c, Ambient.deriv slot b c * Ambient.coord a c
    have ht (x) (hx : x ∈ Z) : T (map inc x) ∈ extend B := by
      have h := in_extend (H.cartan x hx a b e)
      simp only [map_add,map_theta,real_theta,map_sum,map_deriv,map_coord] at h
      simp only [T,LinearMap.add_apply,LinearMap.sum_apply,End.mul_apply]
      exact h
    have h := lift_law Z B T ht v hv
    simp only [T,LinearMap.add_apply,LinearMap.sum_apply,End.mul_apply] at h
    exact h

theorem exact [DecidableEq J] (H : Conditions slot z Z B)
    (h : Fintype.card J + i < Fintype.card R) : Z ≤ B :=
  fun v hv => descend B v (H.real.exact_general h (in_extend hv))

end Conditions
end HaefligerThurston.HigherReal.Basic
