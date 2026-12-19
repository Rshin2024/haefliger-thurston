import FourierVerticalPrepare
/-!
# Global reparameterization and first-order variation of parallel slices
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {S T E F : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open FiniteSlot

lemma bounded_shift {f : T→F} {g : S→T} (hf : Bounded f) (hg : Bounded g)
    (L : S→L[ℝ]T) : Bounded (f ∘ (g+⇑L)) := by
  apply Bounded.of_size (hf.smooth.comp (hg.smooth.add L.contDiff))
  intro n
  obtain ⟨b,hb⟩ := hf.size n
  obtain ⟨a,ha⟩ := hg.size n
  have v := (ha 0).nonneg
  have u := (hb 0).nonneg
  have e : 1≤a+‖L‖+1 := le_add_of_nonneg_left (by positivity)
  refine ⟨Gauge.price n b (a+‖L‖+1),fun z i hi => ?_⟩
  have h (j : ℕ) (hj : 1≤j) (b : j≤ i) :
      ‖iteratedFDeriv ℝ j (g+⇑L) z‖ ≤ (a+‖L‖+1)^j := by
    rw [iteratedFDeriv_add (hg.smooth.of_le (by simp)) L.contDiff,Pi.add_apply]
    apply (norm_add_le _ _).trans
    apply le_trans _ (le_self_pow₀ e (by omega))
    refine le_trans (add_le_add (ha z _ (b.trans hi)) ?_)
      (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
    change ‖iteratedFDeriv ℝ j (L ∘ id) z‖≤‖L‖
    exact (L.norm_iteratedFDeriv_comp_left (show ContDiffAt ℝ ∞ id z from contDiffAt_id)
      (by simp)).trans (mul_le_of_le_one_right (norm_nonneg _) (Rapid.id_bound j hj _))
  apply (norm_iteratedFDeriv_comp_le (n:=i) hf.smooth (hg.smooth.add L.contDiff)
    (by simp) z ((hb _).mono hi le_rfl) h).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi)) u)
    (pow_le_pow_right₀ e hi) (by positivity) (by positivity)

lemma reparam {f : T→Equiv.Perm E} {g : S→T} (hf : Global f) (hg : Bounded g) :
    Global (f ∘ g) := by
  let L := (ContinuousLinearMap.inr ℝ T E).comp (ContinuousLinearMap.snd ℝ S E)
  let v := (ContinuousLinearMap.inl ℝ T E) ∘ (g ∘ ContinuousLinearMap.fst ℝ S E)
  have p : Bounded v := (hg.pre _).post _
  have e (z : S × E) : (v+⇑L) z=(g z.1,z.2) := by
    change (g z.1,(0:E))+((0:T),z.2)=_
    simp
  constructor
  · rw [show shift (f ∘ g) = shift f ∘ (v+⇑L) by funext z;rw [Function.comp_apply,e];rfl]
    exact bounded_shift hf.forward p L
  · rw [show shift (f ∘ g)⁻¹ = shift f⁻¹ ∘ (v+⇑L) by funext z;rw [Function.comp_apply,e];rfl]
    exact bounded_shift hf.inverse p L

lemma const_size (x : E) (n : ℕ) : Rapid.Size (fun _ : S => x) n ‖x‖ := by
  intro z j _
  by_cases e : j=0
  · rw [e,norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne e]
    simp

set_option maxHeartbeats 240000 in
lemma shift_size {f : E→F} (h : Bounded f) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x y, Rapid.Size ((fun z => f (x+z))-(fun z => f (y+z))) n
      (C*‖x-y‖) := by
  obtain ⟨b,hb⟩ := h.size (n+1)
  have h₀ := (hb 0).nonneg
  refine ⟨b+1,by positivity,fun x y z i hi => ?_⟩
  have u : ContDiff ℝ ∞ (fun z => f (x+z)) := h.smooth.comp (contDiff_const.add contDiff_id)
  have v : ContDiff ℝ ∞ (fun z => f (y+z)) := h.smooth.comp (contDiff_const.add contDiff_id)
  rw [iteratedFDeriv_sub_apply (u.of_le (by simp)).contDiffAt (v.of_le (by simp)).contDiffAt,
    iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left]
  have k := lipschitzWith_of_nnnorm_fderiv_le (C:=⟨b,h₀⟩)
    (h.smooth.differentiable_iteratedFDeriv (m:=i) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i)))
    (fun t => by change ‖fderiv ℝ (iteratedFDeriv ℝ i f) t‖≤b
                 rw [norm_fderiv_iteratedFDeriv];exact hb _ _ (Nat.succ_le_succ hi))
  apply (k.norm_sub_le _ _).trans
  rw [add_sub_add_right_eq_sub]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end HaefligerThurston.Fourier.Vertical
