import WeightedCESplit

/-!
# The leading term of the split homotopy

Filtration j counts strictly fewer than j unmarked slots beyond the mandatory
inner prefix and the marked outer slot.  We prove the associated-graded
formula on the actual exterior algebra, retaining homogeneous degree.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {I A J O : Submodule ℚ L} {n p q r : ℕ} {u v w : E L}

structure LocalStep (I A J O : Submodule ℚ L) (n : ℕ) where
  θ : L →ₗ[ℚ] L
  H : E L →ₗ[ℚ] E L
  incl : I ≤ A
  larger : A ≤ J
  image : ∀ x, θ x ∈ A
  inner : ∀ x ∈ I, θ x = x
  outer : ∀ x ∈ O, θ x = 0
  degree : ∀ p : ℕ, 1 ≤ p → p ≤ n → ∀ u ∈ W A p, H u ∈ W J (p+1)
  contract : ∀ p : ℕ, 1 ≤ p → p ≤ n → ∀ u ∈ W A p, d (H u) + H (d u) = u

namespace LocalStep

variable (S : LocalStep I A J O n)

lemma leading_mem (hp : 1 ≤ p) (hn : p ≤ n) (hu : u ∈ W A p) (hv : v ∈ marked O r)
    (hw : w ∈ W ⊤ q) :
    S.H u * (v*w) ∈ filt J O (p+r+q+2) (r+q+1) :=
  filt_mul (by omega : 1 ≤ p+1) (by omega) (by omega)
    (S.degree _ hp hn _ hu) (mark_join hv hw)

lemma splitRec_error (hp : 1 ≤ p) (hn : p+q ≤ n) (hu : u ∈ W A p)
    (hv : v ∈ marked O r) (hw : w ∈ W ⊤ q) :
    splitRec S.θ S.H w u v - S.H u * (v*w) ∈ filt J O (p+r+q+2) (r+q) := by
  induction hw using W_induction generalizing p r u v with
  | scalar a =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      splitRec_one,mul_smul_comm,mul_one,mul_smul_comm,sub_self]
    exact Submodule.zero_mem _
  | add q x y _ _ h1 h2 =>
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,mul_add,mul_add,add_sub_add_comm]
    exact Submodule.add_mem _ (h1 hp hn hu hv) (h2 hp hn hu hv)
  | cons q x w _ hw ih =>
    let T := filt J O (p+r+(q+1)+2) (r+(q+1))
    have h1 : splitRec S.θ S.H w (u * ι ℚ (S.θ x)) (σ v) ∈ T := by
      have a := ih (p := p+1) (r := r) (by omega) (by omega)
        (snoc_mem hu (S.image x)) (σ_mark hv)
      have b := S.leading_mem (p := p+1) (by omega) (by omega)
        (snoc_mem hu (S.image x)) (σ_mark hv) hw
      have c := Submodule.add_mem _ (filt_mono (Nat.le_succ _) a) b
      rw [sub_add_cancel] at c
      unfold T
      rwa [show p+r+(q+1)+2 = p+1+r+q+2 by omega,show r+(q+1)=r+q+1 by omega]
    have h2 : splitRec S.θ S.H w u (v * ι ℚ (x-S.θ x))
        - S.H u * (v * ι ℚ (x-S.θ x) * w) ∈ T := by
      have a := ih (p := p) (r := r+1) hp (by omega) hu
        (mark_join hv (single_mem (x := x-S.θ x) Submodule.mem_top))
      unfold T
      rwa [show p+r+(q+1)+2 = p+(r+1)+q+2 by omega, show r+(q+1)=r+1+q by omega]
    have h3 : S.H u * (v * ι ℚ (S.θ x) * w) ∈ T := by
      rw [move, mul_assoc, ← mul_assoc (S.H u)]
      exact filt_mul (p := p+2) (q := r+q) (by omega) (by omega) (by omega)
        (snoc_mem (S.degree _ hp (by omega) _ hu) (S.larger (S.image x)))
        (mark_join (σ_mark hv) hw)
    have c := T.sub_mem (T.add_mem h1 h2) h3
    rw [splitRec_cons,← mul_assoc v]
    convert c using 1
    rw [map_sub,mul_sub,sub_mul,mul_sub]
    abel

lemma split_error (hp : 1 ≤ p) (hn : p+q ≤ n) (hu : u ∈ W I p) (hv : v ∈ marked O q) :
    splitH S.θ S.H (u*v) - S.H u * v ∈ filt J O (p+q+2) q := by
  refine mark_induction hv ?_ ?_
  · intro x hx w hw
    rw [splitH_head _ _ S.inner hu x (S.outer x hx)]
    have h := S.splitRec_error hp hn (W_mono S.incl hu)
      (r := 0) (v := ι ℚ x) (by rw [marked_zero]; exact single_mem hx) hw
    simpa only [Nat.add_zero,Nat.zero_add] using h
  · intro a b ha hb
    rw [mul_add,map_add,mul_add,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb

lemma split_mem (hp : 1 ≤ p) (hn : p+q ≤ n) (hu : u ∈ W I p) (hv : v ∈ marked O q) :
    splitH S.θ S.H (u*v) ∈ filt J O (p+q+2) (q+1) := by
  have h := filt_mono (Nat.le_succ _) (S.split_error hp hn hu hv)
  have a : S.H u * v ∈ filt J O (p+q+2) (q+1) :=
    filt_mul (by omega : 1 ≤ p+1) (by omega) (by omega)
      (S.degree _ hp (by omega) _ (W_mono S.incl hu)) hv
  simpa only [sub_add_cancel] using Submodule.add_mem _ h a

end LocalStep

end
end HaefligerThurston.WeightedCE
