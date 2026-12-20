import CollarFactor
import FactorRealDifference
import FactorRealEmbedding
import FactorRealConjugate

/-!
# A linear Sobolev pullback estimate at the same derivative order

On the right, a fixed chart acts on every argument slot. The pointwise
norm bound for the composed jet uses the sum of the outer arrays at
the image point. Its L² norm costs one change of variables.
-/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {n m : ℕ} {f g : Space I → Space I} {T : Space I ≃ₜ Space I} {M : ℝ}

def H (n : ℕ) (g : Diff (Space I)) := total μ n (move g)
omit [μ.IsAddHaarMeasure] in
lemma H_nn (n : ℕ) (g : Diff (Space I)) : 0 ≤ H μ n g := total_nn ..

omit [DecidableEq I] in
lemma move_compact (g : Diff (Space I)) : HasCompactSupport (move g) := by
  obtain ⟨R,hR⟩ := Rapid.support g
  exact HasCompactSupport.intro (isCompact_closedBall (0:Space I) R)
    (fun _ hx => sub_eq_zero.mpr ((Inside.fixes (u:=g) hR) _ hx))

omit [DecidableEq I] in
def homeo (g : Diff (Space I)) : Space I ≃ₜ Space I where
  toEquiv := g.val
  continuous_toFun := (smooth g).continuous
  continuous_invFun := (smooth g⁻¹).continuous

lemma total_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (kf : HasCompactSupport f) (kg : HasCompactSupport g) (n : ℕ) :
    total μ n (f+g) ≤ total μ n f + total μ n g := by
  unfold total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => order_add μ hg hf kg kf _)

omit [μ.IsAddHaarMeasure] in
lemma total_scale (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    total μ n (t • f) = t * total μ n f := by
  rw [total,total,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => order_scale μ hf ht _)

def majorant (n : ℕ) (f : Space I → Space I) (x : Space I) :=
  ∑ i ∈ Finset.range (n+1), ‖components I f i x‖

lemma norm_le (hf : ContDiff ℝ ∞ f) (x : Space I) (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ majorant n f x :=
  (array_to_op hf m x).trans
    (Finset.single_le_sum (f:=fun i => ‖components I f i x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

omit [DecidableEq I] in
lemma sum_L2 {u : ℕ → Space I → ℝ} {v : ℕ → ℝ} (h : ∀ i, L2Bound μ (u i) (v i))
    (n : ℕ) : L2Bound μ (fun x => ∑ i ∈ Finset.range (n+1), u i x)
      (∑ i ∈ Finset.range (n+1), v i) := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    exact ih.add (h _)

lemma pull_majorant (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hi : ContDiff ℝ ∞ (⇑T.symm)) (hm : 1 ≤ M)
    (hT : ∀ x, ‖fderiv ℝ T.symm x‖ ≤ M) (n : ℕ) :
    L2Bound μ (majorant n f ∘ T) (M ^ Module.finrank ℝ (Space I) * total μ n f) := by
  let J := M ^ Module.finrank ℝ (Space I)
  have hj : 1 ≤ J := one_le_pow₀ hm
  have d (x : Space I) : |(fderiv ℝ T.symm x).det| ≤ J := det_bound μ _ (hT x)
  have le : Real.sqrt J ≤ J := (Real.sqrt_le_iff).mpr
    ⟨zero_le_one.trans hj, by nlinarith⟩
  let v := fun i => J * orderNorm μ i f
  let u := fun i (x : Space I) => ‖components I f i (T x)‖
  have b (i : ℕ) : L2Bound μ (u i) (v i) :=
    ⟨((components_smooth hf i).continuous.comp T.continuous).norm,
      ((component_compact hk i).comp_homeomorph T).norm,
      (pull_size μ hf hk hi d (zero_le_one.trans hj) i).trans
        (mul_le_mul_of_nonneg_right le (order_nn ..))⟩
  rw [total,Finset.mul_sum]
  exact sum_L2 μ b n

def arrayCost (I : Type) [Fintype I] (n : ℕ) : ℝ :=
  Real.sqrt (Fintype.card (Fin n → I)) * n.factorial

lemma order_pull (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ (⇑T)) (hi : ContDiff ℝ ∞ (⇑T.symm)) (hm : 1 ≤ M)
    (hT : ∀ x, ‖fderiv ℝ T.symm x‖ ≤ M)
    (hF : ∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i T x‖ ≤ M ^ i) :
    orderNorm μ n (f ∘ T) ≤ arrayCost I n * M^n *
      (M ^ Module.finrank ℝ (Space I) * total μ n f) := by
  have hM := zero_le_one.trans hm
  apply ((pull_majorant μ hf hk hi hm hT n).scale
    (show 0 ≤ arrayCost I n * M^n by unfold arrayCost; positivity)).certify
  intro x
  have a := norm_iteratedFDeriv_comp_le (n:=n) hf hs (by simp) x
    (fun i h => norm_le hf _ h) (fun i h e => hF i h e x)
  apply (op_to_array (hf.comp hs) n x).trans
  apply (mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg _)).trans
  exact le_of_eq (by unfold arrayCost; simp only [Function.comp_apply]; ring)

def sumCost (I : Type) [Fintype I] (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), arrayCost I i

lemma sumCost_nn (I : Type) [Fintype I] (n : ℕ) : 0 ≤ sumCost I n :=
  Finset.sum_nonneg (fun _ _ => by unfold arrayCost; positivity)

theorem total_pull (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ (⇑T)) (hi : ContDiff ℝ ∞ (⇑T.symm)) (hm : 1 ≤ M)
    (hT : ∀ x, ‖fderiv ℝ T.symm x‖ ≤ M)
    (hF : ∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i T x‖ ≤ M ^ i) :
    total μ n (f ∘ T) ≤ sumCost I n * M^(n+Module.finrank ℝ (Space I)) * total μ n f := by
  have hM := zero_le_one.trans hm
  rw [sumCost,pow_add,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi'
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
  apply (order_pull μ hf hk hs hi hm hT (fun j h₁ h₂ => hF j h₁ (h₂.trans h))).trans
  have hc : 0 ≤ arrayCost I i := by unfold arrayCost; positivity
  rw [mul_assoc (arrayCost I i),← mul_assoc (M^i),← mul_assoc (arrayCost I i)]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm h) (by positivity)) hc)
    (total_mono μ h f) (total_nn ..) (by positivity)

end HaefligerThurston.Collar.Sobolev
