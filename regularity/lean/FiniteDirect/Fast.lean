import FiniteDirect.Order
import FiniteDirect.FastPolar

/-! Smooth maps with uniformly small image and large derivative on
a coordinate plane. One transverse coordinate suffices. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast
open scoped ContDiff

/-- The first `i` coordinate directions of `Model n`. -/
def plane (n i : ℕ) : Set (Model n) := {x | ∀ j : Fin n, i ≤ j.val → x j = 0}

variable {n i : ℕ}

omit [FiniteDirect.Regularity] in
private lemma coord_norm {x : Model n} {B : ℝ} (hb : 0 ≤ B) (h : ∀ j, |x j| ≤ B) :
    ‖x‖ ≤ Real.sqrt (n * B^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  have ht (j : Fin n) (_ : j ∈ Finset.univ) : x j ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hb).mpr (h j)
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun j => x j ^ 2) (B ^ 2) ht

omit [FiniteDirect.Regularity] in
private lemma polar_range {x : Model n} {B : ℝ} (a b : Fin n) (hb : 0 ≤ B)
    (hx : |x b| ≤ B) (j : Fin n) (hj : j ≠ a → |x j| ≤ B) :
    |polar a b (B+1) x j| ≤ 2*B+1 := by
  have ht (t : ℝ) (h : |t| ≤ 1) : |(B+1+x b)*t| ≤ 2*B+1 := by
    rw [abs_mul]
    have hu := abs_le.mp hx
    rw [abs_of_nonneg (show 0 ≤ B+1+x b by linarith)]
    exact (mul_le_of_le_one_right (by linarith) h).trans (by linarith)
  rw [polar_apply]
  split
  · exact ht _ (Real.abs_sin_le_one _)
  rename_i ha
  split
  · exact ht _ (Real.abs_cos_le_one _)
  exact (hj ha).trans (by linarith)

/-- If coordinates from `i` onward lie in a box, fold the preceding
angles one at a time into a larger box without decreasing any derivative norm. -/
lemma bounded_map (hi : i < n) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ f : Model n → Model n, ContDiff ℝ FiniteDirect.order f ∧
      ∀ x : Model n, (∀ j : Fin n, i ≤ j.val → |x j| ≤ B) →
        ‖f x‖ ≤ C ∧ ∀ v, ‖v‖ ≤ ‖fderiv ℝ f x v‖ := by
  induction i generalizing B with
  | zero =>
    refine ⟨Real.sqrt (n * B^2), Real.sqrt_nonneg _, id, contDiff_id, fun x hx => ?_⟩
    exact ⟨coord_norm hB (fun j => hx j (Nat.zero_le _)), fun v => by
      rw [fderiv_id, ContinuousLinearMap.id_apply]⟩
  | succ i ih =>
    let a : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    let b : Fin n := ⟨i+1,hi⟩
    have hab : a ≠ b := fun h => Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val h)
    let g := polar a b (B+1)
    have hg : ContDiff ℝ FiniteDirect.order g := polar_smooth _ _ _
    obtain ⟨C,hC,f,hf,he⟩ := ih (Nat.lt_of_succ_lt hi) (2*B+1) (by linarith)
    refine ⟨C,hC,f ∘ g,hf.comp hg,fun x hx => ?_⟩
    have hxb := hx b le_rfl
    have hxs (j : Fin n) (hj : i ≤ j.val) : |g x j| ≤ 2*B+1 := by
      apply polar_range a b hB hxb
      intro hja
      apply hx
      exact Nat.lt_of_le_of_ne hj (fun e => hja (Fin.ext e.symm))
    obtain ⟨hr,hd⟩ := he (g x) hxs
    refine ⟨hr,fun v => ?_⟩
    have hrad : 1 ≤ B+1 + x b := by linarith [(abs_le.mp hxb).1]
    rw [fderiv_comp x ((hf.differentiable (by simp)) _) ((hg.differentiable (by simp)) _),
      ContinuousLinearMap.comp_apply]
    exact (polar_expands hab hrad v).trans (hd _)

/-- Output scaling gives a prescribed radius. Input scaling restores
a prescribed expansion in all ambient tangent directions on the plane. -/
theorem exists_map (hi : i < n) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    ∃ Φ : Model n → Model n, ContDiff ℝ FiniteDirect.order Φ ∧
      ∀ x ∈ plane n i, ‖Φ x‖ < ε ∧ ∀ v, M * ‖v‖ ≤ ‖fderiv ℝ Φ x v‖ := by
  obtain ⟨C,hC,f,hf,he⟩ := bounded_map hi 0 le_rfl
  let a := ε / (C+1)
  have ha : 0 < a := div_pos hε (by linarith)
  let N := M / a
  have hN : 0 < N := div_pos hM ha
  let g : Model n → Model n := N • (id : Model n → Model n)
  have hg : ContDiff ℝ FiniteDirect.order g := contDiff_id.const_smul N
  refine ⟨a • (f ∘ g), (hf.comp hg).const_smul a, fun x hx => ?_⟩
  have hxs (j : Fin n) (hj : i ≤ j.val) : |g x j| ≤ 0 := by
    change |N * x j| ≤ 0
    rw [hx j hj, mul_zero, abs_zero]
  obtain ⟨hr,hd⟩ := he (g x) hxs
  constructor
  · change ‖a • f (g x)‖ < ε
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_lt_mul_of_pos_left (show ‖f (g x)‖ < C+1 by linarith) ha).trans_eq
      (div_mul_cancel₀ _ (by linarith : C+1 ≠ 0))
  intro v
  have hgd : HasFDerivAt g (N • ContinuousLinearMap.id ℝ (Model n)) x :=
    (hasFDerivAt_id _).const_smul _
  have hfd := ((hf.differentiable (by simp)) (g x)).hasFDerivAt
  rw [((hfd.comp x hgd).const_smul a).fderiv, smul_apply,
    ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg ha.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hd (N • v)) ha.le)
  rw [norm_smul, Real.norm_of_nonneg hN.le, ← mul_assoc, show a*N = M from mul_div_cancel₀ _ ha.ne']

end FiniteOrderTools.FiniteGerms.Fast
