import FactorGNMajorant
import FactorIdentify

/-!
# Tensor interpolation majorants in the Euclidean homogeneous norm

Expand all ordered derivatives in an orthonormal basis of the output.
Scalar interpolation and the finite sum bound produce an integral
majorant for the full tensor at an intermediate order.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open GN Kernel MeasureTheory
open scoped ContDiff RealInnerProductSpace

variable {I X : Type*}

lemma dirs_list (e : I → X) (j : ℕ) (u : Fin j → I) :
    ∃ t : List I, t.length = j ∧ t.map e = dirs e j u := by
  induction j with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ j ih =>
    obtain ⟨t,ht,h⟩ := ih (Fin.tail u)
    exact ⟨t ++ [u 0],by simp [ht],by simp [dirs,h]⟩

variable [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  [∀ k, FiniteDimensional ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X} {e : I → X}

/-- For each specified order the loss constant is chosen before the
field and the positive lower and upper bounds. -/
theorem tensor_interpolation (he : Ordered D e) (hB : IsCompact B)
    (k : ℕ) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A H : ℝ), 0 < A → 0 < H → ∀ h : sections D B,
      (∀ x, ‖h.val k x‖ ≤ A) → homogeneous μ hB (k+m) h ≤ H →
      Majorizes μ A H ((j:ℝ)/m) C (fun x => ‖h.val (k+j) x‖) := by
  by_cases hz : j = 0
  · subst j
    refine ⟨1,zero_le_one,?_⟩
    intro A H _ _ h h0 _
    refine ⟨fun _ => 0, continuous_const, HasCompactSupport.zero, fun _ => le_rfl,?_,?_⟩
    · rw [integral_zero]; exact sq_nonneg _
    · intro x
      simpa using pow_le_pow_left₀ (norm_nonneg _) (h0 x) 2
  let J := (Fin j → I) × Fin (Module.finrank ℝ (V k))
  let O := stdOrthonormalBasis ℝ (V k)
  let L := fun i => InnerProductSpace.toDual ℝ (V k) (O i)
  have hL (i) : ‖L i‖ ≤ 1 := by
    unfold L
    rw [LinearIsometryEquiv.norm_map,O.norm_eq_one]
  refine ⟨((Fintype.card J : ℝ)+1)^2 * (loss m j)^2, by positivity,?_⟩
  intro A H ha hh h h0 h1
  let F := fun i : J => derivatives (dirs e j i.1) (L i.2 ∘ (h.val k))
  have hf (i : J) : ContDiff ℝ ∞ (F i) :=
    derivatives_cont ((L i.2).contDiff.comp (smooth h k)) _
  have hk (i : J) : HasCompactSupport (F i) :=
    derivatives_support ((compact_component hB h k).comp_left (g := ⇑(L i.2)) (map_zero _)) _
  apply sum_majorizes μ hm (Nat.pos_of_ne_zero hz) hj ha hh F _
    (fun i => (hf i).continuous) hk
  · intro i
    obtain ⟨t,ht,hdir⟩ := dirs_list e j i.1
    have h' := projected_interpolation μ he hB h k (L i.2) (hL i.2) hm ha.le h0 h1 t
      (by omega) (by omega)
    rw [ht,hdir] at h'
    exact h'
  · intro x
    unfold J F
    rw [Fintype.sum_prod_type,← ordered_sum he h k j]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro u _
    simp only [linear_derivatives _ (smooth h k), Function.comp_apply, L,
      InnerProductSpace.toDual_apply_apply]
    simpa only [Real.norm_eq_abs] using
      (O.sum_sq_norm_inner_right (derivatives (dirs e j u) (h.val k) x)).symm

end HaefligerThurston.Factor.Jets
