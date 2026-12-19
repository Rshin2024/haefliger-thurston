import FactorL2

/-!
# Tame multiplication by a fixed cutoff

The homogeneous derivative of the product is bounded by a fixed
linear combination of lower component norms. After subtracting the
leading term no order-r derivative of the displacement remains.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open MeasureTheory Set Metric Partitions
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  {ψ : Space I → ℝ} {g : Space I → Space I}

omit [DecidableEq I] in
lemma coeffs (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (r : ℕ) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧
      ∀ i x, (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ ≤ b i := by
  choose M hM using fun i => (hk.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (hs.continuous_iteratedFDeriv (by simp))
  refine ⟨fun i => r.choose i * M i,?_,?_⟩
  · intro i
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hM i 0))
  · intro i x
    exact mul_le_mul_of_nonneg_left (hM i x) (by positivity)

lemma cutoff_point {r : ℕ} {b : ℕ → ℝ} (hs : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ i x, (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ ≤ b i)
    (x : Space I) :
    ‖iteratedFDeriv ℝ r (ψ • g) x‖ ≤
      ∑ i ∈ Finset.range (r+1), b i * ‖components I g (r-i) x‖ := by
  apply (norm_iteratedFDeriv_smul_le hs hg x (n := r) (by simp)).trans
  apply Finset.sum_le_sum
  intro i _
  have he : ‖iteratedFDeriv ℝ (r-i) g x‖ ≤ ‖components I g (r-i) x‖ := by
    rw [components_eq hg]
    exact operator_le _ _
  exact mul_le_mul (hb i x) he (norm_nonneg _)
    (le_trans (by positivity) (hb i x))

lemma cutoff_error_point {r : ℕ} {b : ℕ → ℝ} (hs : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ i x, (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ ≤ b i)
    (x : Space I) (v : Fin r → Space I) {M : ℝ} (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖cutoffError ψ g x v‖ ≤
      ∑ i ∈ Finset.range r, (b (i+1)*M^r) * ‖components I g (r-(i+1)) x‖ := by
  have hprod : ∏ i, ‖v i‖ ≤ M^r := by
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => norm_nonneg (v i)) (fun i _ => hv i)
  apply (cutoff_bound hs hg x v).trans
  apply le_trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_right_comm (b (i+1))]
  have hh : ‖iteratedFDeriv ℝ (r-(i+1)) g x‖ ≤ ‖components I g (r-(i+1)) x‖ := by
    rw [components_eq hg]
    exact operator_le _ _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hb _ x) hh (norm_nonneg _) (le_trans (by positivity) (hb _ x)))
    ((Finset.prod_nonneg fun i _ => norm_nonneg (v i)).trans hprod)

lemma axes_norm {r : ℕ} (u : Fin r → I) (i) : ‖axes u i‖ = 1 := by
  rw [axes,axis,← EuclideanSpace.basisFun_apply]
  exact OrthonormalBasis.norm_eq_one ..

variable (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

theorem cutoff_norm (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Space I → Space I, ContDiff ℝ ∞ g → HasCompactSupport g →
      orderNorm μ r (ψ • g) ≤ C * total μ r g := by
  obtain ⟨b,_,hb⟩ := coeffs hs hk r
  let L := ∑ i ∈ Finset.range (r+1), b i ^ 2
  let C := (Fintype.card (Fin r → I) : ℝ) * L * (r+1)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro g hg hkg
  have hf : ContDiff ℝ ∞ (ψ • g) := hs.smul hg
  have hf' : HasCompactSupport (ψ • g) := hk.smul_right
  let w := components I (ψ • g) r
  have hw : Continuous w := (components_smooth hf r).continuous
  have hw' : HasCompactSupport w := component_compact hf' r
  have hi (u : Fin r → I) : Integrable (fun x => ‖w x u‖^2) μ := by
    let A : Level I r →L[ℝ] Space I := PiLp.proj 2 _ u
    exact square_integrable (A.continuous.comp hw) (hw'.comp_left (map_zero A))
  have ht := total_nn μ r g
  apply (sq_le_sq₀ (order_nn ..) (mul_nonneg (Real.sqrt_nonneg _) ht)).mp
  rw [order_sq,mul_pow,Real.sq_sqrt hC]
  unfold C
  rw [mul_assoc (Fintype.card (Fin r → I) : ℝ),mul_assoc (Fintype.card (Fin r → I) : ℝ)]
  apply array_sq w hi
  intro u
  have hh (x) : ‖w x u‖ ≤ ∑ i ∈ Finset.range (r+1), b i * ‖components I g (r-i) x‖ := by
    unfold w
    rw [components_apply hf]
    exact (inner_direction _ _ (axes u) (fun i => (axes_norm u i).le)).trans
      (cutoff_point hs hg hb x)
  have hi' (i : ℕ) : Integrable (fun x => ‖components I g (r-i) x‖^2) μ :=
    square_integrable (components_smooth hg _).continuous (component_compact hkg _)
  apply (lincomb_sq _ _ b (fun i x => ‖components I g (r-i) x‖)
    (fun x => norm_nonneg (w x u)) (fun i _ => hi' i) hh).trans
  rw [mul_assoc L]
  apply mul_le_mul_of_nonneg_left _ hL
  have he (i : ℕ) : (∫ x, ‖components I g (r-i) x‖^2 ∂μ) ≤ (total μ r g)^2 := by
    rw [← order_sq]
    exact pow_le_pow_left₀ (order_nn ..) (order_le_total μ (Nat.sub_le _ _) g) 2
  apply (Finset.sum_le_sum (fun i _ => he i)).trans_eq
  simp

end HaefligerThurston.Factor.Coordinates
