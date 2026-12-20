import EvaluationExact
import Mathlib.Analysis.Calculus.ContDiff.Bounds
/-!
# Conversion between coordinate partials and Fréchet operator norms

The input conversion costs no factor. On the output a dimension- and
order-dependent constant suffices with the same derivative order.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : ℝ}

def Frechet (m : ℕ) (B : ℝ) (F : Space ι → Space ι) :=
  ∀ x k, k ≤ m → ‖iteratedFDeriv ℝ k F x‖ ≤ B

lemma unit_norm (i : ι) : ‖unit i‖ = 1 := by simp [unit]

lemma jet_le (f : Fun ι) (x : Space ι) (l : List ι) :
    |jet f x l| ≤ ‖iteratedFDeriv ℝ l.length f.val x‖ := by
  induction l generalizing f with
  | nil =>
    rw [List.length_nil,norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact le_rfl
  | cons i l ih =>
    rw [List.length_cons,jet_cons,←norm_iteratedFDeriv_fderiv]
    have h := norm_iteratedFDeriv_clm_apply_const (c:=unit i)
      ((smooth f).fderiv_right (m:=∞) (by simp)).contDiffAt
      (show (l.length : WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
    rw [unit_norm,one_mul] at h
    exact (ih (d i f)).trans h

omit [DecidableEq ι] in
lemma proj_norm (i : ι) : ‖EuclideanSpace.proj (𝕜:=ℝ) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v;rw [one_mul]
  exact PiLp.norm_apply_le v i

theorem Size.of_frechet (g : Input ι) (h : Frechet m B (fun x => g.perm x - x)) :
    Size m B g := by
  intro i x l hl
  rw [one_pow,mul_one]
  have hs : ContDiff ℝ ∞ (fun x => g.perm x - x) := g.forward.sub contDiff_id
  have he := (EuclideanSpace.proj (𝕜:=ℝ) i).norm_iteratedFDeriv_comp_left
    hs.contDiffAt (show (l.length : WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
  exact (jet_le (g.shift i) x l).trans
    (he.trans ((mul_le_of_le_one_left (norm_nonneg _) (proj_norm i)).trans (h x l.length hl)))

lemma scalar_clm {T : Space ι →L[ℝ] ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖T (unit i)‖ ≤ B) : ‖T‖ ≤ Fintype.card ι * B := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have he (i : ι) : ‖T (v i • unit i)‖ ≤ B := by
    rw [map_smul,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le v i).trans hv.le)).trans (h i)
  rw [←basis_repr v,map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => he i)).trans ?_)
  rw [Finset.card_univ,nsmul_eq_mul]

lemma vector_norm {x : Space ι} (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ Fintype.card ι * B := by
  have e (i : ι) : ‖x i • unit i‖ ≤ B := by rw [norm_smul,unit_norm,mul_one];exact h i
  rw [←basis_repr x]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => e i)).trans ?_)
  rw [Finset.card_univ,nsmul_eq_mul]

lemma scalar_bound {f : Fun ι} {x : Space ι} (h : At 1 m 0 B f x) :
    ‖iteratedFDeriv ℝ m f.val x‖ ≤ (Fintype.card ι:ℝ)^m * B := by
  have hB := h.nn
  induction m generalizing f with
  | zero => rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,Real.norm_eq_abs];exact h.base
  | succ m ih =>
    rw [←norm_iteratedFDeriv_fderiv,pow_succ']
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    rw [mul_assoc (Fintype.card ι:ℝ),mul_assoc (Fintype.card ι:ℝ)]
    apply scalar_clm (by positivity)
    intro i
    have h' := ih ((h.spend (n:=0) le_rfl le_rfl).deriv_high i |>.enlarge zero_le_one (by rw [mul_one]))
    have he := ((ContinuousLinearMap.apply ℝ ℝ) (unit i)).iteratedFDeriv_comp_left
      ((smooth f).fderiv_right (m:=∞) (by simp)).contDiffAt
      (show (m : WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
    have e := (iteratedFDeriv ℝ m (d i f).val x).le_opNorm v
    apply le_trans _ (mul_le_mul_of_nonneg_right h' (by positivity))
    change ‖iteratedFDeriv ℝ m (⇑((ContinuousLinearMap.apply ℝ ℝ) (unit i)) ∘ fderiv ℝ f.val) x v‖
      ≤ _ at e
    rw [he] at e
    exact e

def normCost (ι : Type) [Fintype ι] (m : ℕ) := (1+(Fintype.card ι:ℝ))^(m+1)

theorem Difference.frechet {G F : Space ι → Space ι} (h : Difference G F m B)
    (hB : 0 ≤ B) (hs : ContDiff ℝ ∞ (fun x => G x - F x)) :
    Frechet m (normCost ι m * B) (fun x => G x - F x) := by
  intro x k hk
  have he (i : ι) : ‖iteratedFDeriv ℝ k
      (⇑(EuclideanSpace.proj (𝕜:=ℝ) i) ∘ (fun x => G x - F x)) x‖ ≤
      (Fintype.card ι:ℝ)^k * B := by
    obtain ⟨f,hf,hg⟩ := h i
    have e : ⇑(EuclideanSpace.proj (𝕜:=ℝ) i) ∘ (fun x => G x - F x) = f.val :=
      funext fun y => (hf y).symm
    rw [e]
    exact scalar_bound ((hg x).down hk)
  have hn : (Fintype.card ι:ℝ)^(k+1) ≤ normCost ι m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.succ_le_succ hk))
  apply le_trans _ (mul_le_mul_of_nonneg_right hn hB)
  rw [pow_succ']
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [mul_assoc (Fintype.card ι:ℝ),mul_assoc (Fintype.card ι:ℝ)]
  apply vector_norm
  intro i
  have e := he i
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hs.contDiffAt (by simp)] at e
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right e (by positivity))

end HaefligerThurston.Evaluation
