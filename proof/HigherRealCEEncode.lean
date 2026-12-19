import HigherRealCEGrade
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Sign

/-! Alternating encoding of a homogeneous degree and the identities
induced by identities on single ordered words. -/
noncomputable section
namespace HaefligerThurston.Pinned.CE
open Module ExteriorAlgebra
open scoped TensorProduct

variable {A L V P : Type} [CommRing A] [LieRing L] [LieAlgebra A L]
    [AddCommGroup V] [Module A V] [CommRing P] [Algebra A P] {i : ℕ}
    (F : Fin i → L →ₗ[A] P) (C : V →ₗ[A] P)

def ordered (x : Fin i → L) (v : V) : P := (∏ j, F j (x j)) * C v

def alternating : L [⋀^Fin i]→ₗ[A] P :=
  MultilinearMap.alternatization ((MultilinearMap.mkPiAlgebra A (Fin i) P).compLinearMap F)

def exterior : E A L →ₗ[A] P :=
  liftAlternating fun n => if h : i=n then h ▸ alternating F else 0

def encode : Chains A L V →ₗ[A] P :=
  TensorProduct.lift (((LinearMap.mul A P).comp (exterior F)).compl₂ C)

lemma exterior_pure (x : Fin i → L) :
    exterior F (ιMulti A i x) = ∑ σ : Equiv.Perm (Fin i),
      (Equiv.Perm.sign σ : ℤ) • ∏ j, F j (x (σ j)) := by
  rw [exterior,liftAlternating_apply_ιMulti,dite_eq_left rfl,alternating,
    MultilinearMap.alternatization_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma encode_pure (x : Fin i → L) (v : V) :
    encode F C (pure A x v) =
    ∑ σ : Equiv.Perm (Fin i), (Equiv.Perm.sign σ : ℤ) • ordered F C (x ∘ σ) v := by
  change exterior F (ιMulti A i x) * C v = _
  rw [exterior_pure,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_mul_assoc];rfl

/-- Recovering ordered words suffices to recover a general degree-i
chain, up to its factorial. -/
lemma decode_grade (D : P →ₗ[A] Chains A L V)
    (hD : ∀ x v, D (ordered F C x v) = pure A x v)
    {w : Chains A L V} (hw : w ∈ grade A L V i) :
    D (encode F C w) = (i.factorial : A) • w := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,v,rfl⟩ := h
    rw [encode_pure,map_sum]
    have he (σ : Equiv.Perm (Fin i)) :
        D ((Equiv.Perm.sign σ : ℤ) • ordered F C (x ∘ σ) v) = pure A x v := by
      rw [map_zsmul,hD,pure,pure,AlternatingMap.map_perm,TensorProduct.smul_tmul']
      rw [←Units.smul_def,smul_smul,Int.units_mul_self,one_smul]
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k,smul_add]
  | smul r _ _ h => rw [map_smul,map_smul,h,smul_comm]

lemma encode_inj [Algebra ℚ A] (D : P →ₗ[A] Chains A L V)
    (hD : ∀ x v, D (ordered F C x v) = pure A x v)
    {v w : Chains A L V} (hv : v ∈ grade A L V i) (hw : w ∈ grade A L V i)
    (he : encode F C v = encode F C w) : v = w := by
  have h := congrArg D he
  rw [decode_grade F C D hD hv,decode_grade F C D hD hw] at h
  let c := algebraMap ℚ A ((i.factorial : ℚ)⁻¹)
  have hc : c * (i.factorial:A) = 1 := by
    unfold c
    rw [←map_natCast (algebraMap ℚ A),←map_mul,inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr i.factorial_ne_zero),map_one]
  have hh := congrArg (fun u => c • u) h
  simpa only [smul_smul,hc,one_smul] using hh

lemma encode_change (u : End A V) (T : End A P)
    (ho : ∀ x v, ordered F C x (u v) = T (ordered F C x v))
    {w : Chains A L V} (hw : w ∈ grade A L V i) :
    encode F C (changeCoeff L u w) = T (encode F C w) := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,v,rfl⟩ := h
    rw [changeCoeff_pure,encode_pure,encode_pure,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul,ho]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | smul r _ _ h => rw [map_smul,map_smul,h,map_smul,map_smul]

variable [LieRingModule L V] [LieModule A L V]

lemma encode_diag (x : L) (T : End A P)
    (ho : ∀ f v, (∑ j, ordered F C (Function.update f j ⁅x,f j⁆) v) +
      ordered F C f ⁅x,v⁆ = T (ordered F C f v))
    {w : Chains A L V} (hw : w ∈ grade A L V i) :
    encode F C (diag x w) = T (encode F C w) := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f,v,rfl⟩ := h
    rw [diag_pure,map_add,map_sum,encode_pure,encode_pure,map_sum]
    simp only [encode_pure]
    rw [Finset.sum_comm,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_zsmul,←ho,smul_add,Finset.smul_sum]
    congr 1
    symm
    refine Fintype.sum_equiv σ _ _ fun j => ?_
    have eq : Function.update (f ∘ σ) j ⁅x,(f ∘ σ) j⁆ =
        Function.update f (σ j) ⁅x,f (σ j)⁆ ∘ σ := by
      funext k
      by_cases hk : k=j
      · subst k;simp
      · simp [hk,σ.injective.ne hk]
    rw [eq]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | smul r _ _ h => rw [map_smul,map_smul,h,map_smul,map_smul]

end HaefligerThurston.Pinned.CE
