import Family.Base
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Scalar primitives of coordinate slices and contraction against tensor powers. -/

noncomputable section
namespace HTFamily
open scoped ContDiff

variable {d : ℕ}

private theorem r_basis_sum (v : E d) : ∑ i : I d, v i • basis i = v := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, basis]
    using (EuclideanSpace.basisFun (I d) ℝ).sum_repr v

theorem r_dot_power (F : ContinuousMultilinearMap ℝ (fun _ : Fin d => E d) ℝ)
    (A : Matrix d) (v : E d) :
    dot (fun a : Ind d => F (fun j => A (basis (a j)))) (power v) = F (fun _ => A v) := by
  have he : (∑ i : I d, v i • A (basis i)) = A v := by
    conv_rhs => rw [← r_basis_sum v, map_sum]
    simp only [map_smul]
  calc
    _ = ∑ a : Ind d, F.toMultilinearMap (fun j => v (a j) • A (basis (a j))) := by
      unfold dot power
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
      rfl
    _ = F.toMultilinearMap (fun _ => ∑ i : I d, v i • A (basis i)) :=
      (F.toMultilinearMap.map_sum (α := fun _ => I d)
        (fun _ i => v i • A (basis i))).symm
    _ = _ := by rw [he]; rfl

private theorem r_clm_bound (T : E d →L[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i : I d, |T (basis i)| ≤ M) : ‖T‖ ≤ ((2*d : ℕ) : ℝ) * M := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hi (i : I d) : ‖T (v i • basis i)‖ ≤ M := by
    rw [map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le v i).trans hv.le)).trans
      (by rw [Real.norm_eq_abs]; exact h i)
  rw [← r_basis_sum v, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hi i)).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]

/-- Move one distinguished direction to the front by commuting two derivatives at a time. -/
private theorem r_jet_aux {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ψ : X → ℝ) (n k : ℕ) (hp : ContDiff ℝ (↑(k+n)) ψ)
    (a : Fin n → X) (j : Fin n) :
    ∃ f : X → ℝ, ContDiff ℝ (↑(k+1 : ℕ)) f ∧ ∀ x v,
      fderiv ℝ f x v = iteratedFDeriv ℝ n ψ x (Function.update a j v) := by
  induction n generalizing k with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have hD : ContDiff ℝ (↑(k+1 : ℕ)) (iteratedFDeriv ℝ n ψ) :=
      hp.iteratedFDeriv_right (by rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega))
    have hd (x : X) : DifferentiableAt ℝ (iteratedFDeriv ℝ n ψ) x :=
      hD.differentiable (by simp) x
    cases j using Fin.cases with
    | zero =>
      refine ⟨fun x => iteratedFDeriv ℝ n ψ x (Fin.tail a), ?_, ?_⟩
      · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => X) ℝ
          (Fin.tail a)).contDiff.comp hD
      · intro x v
        rw [(hd x).iteratedFDeriv_succ_apply_left', Fin.tail_update_zero, Function.update_self]
    | succ j =>
      have hp' : ContDiff ℝ (↑(k+1+n : ℕ)) ψ := by
        rw [show k+1+n = k+n.succ by omega]
        exact hp
      obtain ⟨f, hf, he⟩ := ih (k+1) hp' (Fin.tail a) j
      have hdf : ContDiff ℝ (↑(k+1 : ℕ)) (fderiv ℝ f) :=
        hf.fderiv_right (by rw [Nat.cast_add (k+1) 1, Nat.cast_one])
      refine ⟨fun x => fderiv ℝ f x (a 0), hdf.clm_apply contDiff_const, ?_⟩
      intro x v
      have hsymm : IsSymmSndFDerivAt ℝ f x :=
        hf.contDiffAt.isSymmSndFDerivAt (by
          simpa using (show (2 : ℕ∞ω) ≤ ↑(k+1+1 : ℕ) by exact_mod_cast (show 2 ≤ k+1+1 by omega)))
      have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
        hdf.differentiable (by simp) x
      rw [(hd x).iteratedFDeriv_succ_apply_left', Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have heq : (fun y => iteratedFDeriv ℝ n ψ y (Function.update (Fin.tail a) j v)) =
          (fun y => fderiv ℝ f y v) := funext fun y => (he y v).symm
      rw [heq, fderiv_clm_apply hdiff (differentiableAt_const (a 0)),
        fderiv_clm_apply hdiff (differentiableAt_const v)]
      simpa using hsymm.eq v (a 0)

theorem r_jet (ψ : E d → ℝ) (hp : ContDiff ℝ d ψ) (a : Ind d) (j : Fin d) :
    ∃ f : Scalar d, ContDiff ℝ 1 f ∧
      (∀ x k, fderiv ℝ f x (basis k) =
        iteratedFDeriv ℝ d ψ x (fun i => basis (Function.update a j k i))) ∧
      ∀ (x : E d) (M : ℝ), (∀ b : Ind d, |iteratedFDeriv ℝ d ψ x (fun i => basis (b i))| ≤ M) →
        ‖fderiv ℝ f x‖ ≤ ((2*d : ℕ) : ℝ) * M := by
  obtain ⟨f, hf, h⟩ := r_jet_aux ψ d 0 (by simpa using hp) (fun i => basis (a i)) j
  have he (x : E d) (k : I d) : fderiv ℝ f x (basis k) =
      iteratedFDeriv ℝ d ψ x (fun i => basis (Function.update a j k i)) := by
    rw [h]
    congr 1
    funext i
    by_cases e : i = j
    · subst i; simp
    · simp [e]
  refine ⟨f, by simpa using hf, he, ?_⟩
  intro x M hm
  apply r_clm_bound _ _ ((abs_nonneg _).trans (hm a))
  intro i
  rw [he]
  exact hm (Function.update a j i)

theorem r_jet_form (g : D d) (hp : ContDiff ℝ d (fun y => Real.log |jac g y|))
    (a : Ind d) (j : Fin d) :
    ∃ f : Scalar d, ContDiff ℝ 1 f ∧
      (∀ x k, fderiv ℝ f x (basis k) = form g x (Function.update a j k)) ∧
      ∀ x, ‖fderiv ℝ f x‖ ≤ ((2*d : ℕ) : ℝ) * ‖form g x‖ := by
  obtain ⟨f, hf, he, hn⟩ := r_jet _ hp a j
  refine ⟨f, hf, he, fun x => hn x _ ?_⟩
  intro b
  change |form g x b| ≤ ‖form g x‖
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

end HTFamily
