import HigherRealFieldBridge

/-! One marked high slot is preserved under a single-slot operator.
The Laurent cost is the ordinary shift in the original scalar space. -/

noncomputable section
namespace HaefligerThurston.Pinned.External
open Module Universal
open scoped TensorProduct

variable {A R J : Type} [AddCommGroup A] [Module ℚ A]

structure Filtration (A : Type) [AddCommGroup A] [Module ℚ A] where
  level : ℤ → ℤ → Submodule ℚ A
  lower : ∀ b r t, t ≤ r → level b r ≤ level b t

namespace Filtration
variable (D : Filtration A) [DecidableEq R]

def bound (u : ℤ → End ℚ A) (d : ℤ) : Prop :=
  ∀ b, 1 ≤ b → ∀ r, ∀ y ∈ D.level b r, u b y ∈ D.level b (r-d*b)

structure Control (W : ℤ → Single R A) : Prop where
  coord : ∀ a : R, D.bound (fun b => (W b).X (none,a)) 0
  deriv : ∀ a : R, D.bound (fun b => (W b).D (none,a)) 0
  pos : D.bound (fun b => ((W b).T none : End ℚ A)) 1
  neg : D.bound (fun b => (↑((W b).T none)⁻¹ : End ℚ A)) 1

def tensors (J : Type) (b r w : ℤ) : Submodule ℚ (Tensor (Option J) A) :=
  Submodule.span ℚ {v | ∃ f : Option J → A, (∀ j, f j ∈ D.level b r) ∧
    (∃ j, f j ∈ D.level b (r+w)) ∧ PiTensorProduct.tprod ℚ f = v}

lemma tensors_mono (J : Type) (b r t w : ℤ) (h : t ≤ r) :
    D.tensors J b r w ≤ D.tensors J b t w := by
  apply Submodule.span_mono
  rintro _ ⟨f,hf,⟨j,hj⟩,rfl⟩
  exact ⟨f,fun i => D.lower _ _ _ h (hf i),⟨j,D.lower _ _ _ (by omega) hj⟩,rfl⟩

def levels (J : Type) : Levels (Tensor (Option J) A) :=
  ⟨D.tensors J,D.tensors_mono J⟩

variable [DecidableEq J]

lemma bound_slot (c : Option J) {u : ℤ → End ℚ A} {d : ℤ} (hd : 0 ≤ d)
    (h : D.bound u d) : (D.levels J).Bound (fun b => oneSlot c (u b)) d := by
  intro b hb r w hw v hv
  have loss : 0 ≤ d*b := mul_nonneg hd (by omega)
  change oneSlot c (u b) v ∈ D.tensors J b (r-d*b) w
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨f,hf,⟨j,hj⟩,rfl⟩ := hx
    rw [slot_tprod]
    refine Submodule.subset_span ⟨_,?_,⟨j,?_⟩,rfl⟩
    · intro i
      by_cases e : i=c
      · subst i;rw [Function.update_self];exact h b hb r _ (hf c)
      · rw [Function.update_of_ne e];exact D.lower _ r _ (by omega) (hf i)
    · by_cases e : j=c
      · subst j
        rw [Function.update_self,show r-d*b+w=r+w-d*b by ring]
        exact h b hb _ _ hj
      · rw [Function.update_of_ne e];exact D.lower _ (r+w) _ (by omega) hj
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

lemma controlled [Fintype J] {W : ℤ → Single R A} (h : D.Control W) :
    Controlled (D.levels J) (fun b => copies (W b) J) where
  X i := D.bound_slot i.1 le_rfl (h.coord i.2)
  derivative i := D.bound_slot i.1 le_rfl (h.deriv i.2)
  pos c := D.bound_slot c (by decide) h.pos
  neg c := D.bound_slot c (by decide) h.neg

end Filtration
end HaefligerThurston.Pinned.External

namespace HaefligerThurston.WeightedCE
open ExteriorAlgebra Pinned Pinned.External

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {I J : Submodule ℚ L} {q : ℕ}

lemma marked_wedge {x : Fin (q+1) → L} (h : ∀ j, x j ∈ I)
    (hi : ∃ j, x j ∈ J) : ιMulti ℚ (q+1) x ∈ markedIn J I q := by
  induction q with
  | zero =>
    obtain ⟨j,hj⟩ := hi
    have e : j = 0 := by omega
    subst j
    rw [ιMulti_succ_apply]
    exact markIn hj (wedge_mem fun k => h k.succ)
  | succ q ih =>
    rw [ιMulti_succ_apply]
    obtain ⟨j,hj⟩ := hi
    cases j using Fin.cases with
    | zero => exact markIn hj (wedge_mem fun k => h k.succ)
    | succ j => exact prefix_markIn (h 0) (ih (fun k => h k.succ) ⟨j,hj⟩)

lemma marked_span (h : J ≤ I) : markedIn J I q ≤ Submodule.span ℚ
    {v | ∃ f : Fin (q+1) → L, (∀ j, f j ∈ I) ∧ (∃ j, f j ∈ J) ∧ ιMulti ℚ (q+1) f = v} := by
  intro z hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ v hv
    have e := W_span hv
    clear hv
    induction e using Submodule.span_induction with
    | mem _ h' =>
      obtain ⟨f,hf,rfl⟩ := h'
      refine Submodule.subset_span ⟨Matrix.vecCons x f,?_,⟨0,by simpa using hx⟩,?_⟩
      · intro j
        exact Fin.cases (by simpa using h hx) (fun j => by simpa using hf j) j
      · rw [ιMulti_succ_apply];simp
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
    | smul c _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h
  · intro _ _ h k;exact Submodule.add_mem _ h k

end HaefligerThurston.WeightedCE
