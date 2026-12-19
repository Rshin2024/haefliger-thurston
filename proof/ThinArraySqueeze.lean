import ThinArrayBand

/-!
# Moving a finite support into the reserved sheet

An elementary compact perturbation acts only in the reserved variables.
It fixes a smaller band pointwise and never increases the norm of the
reserved coordinates anywhere. On a bounded input ball it contracts
these coordinates by a fixed factor until they enter a chosen band.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Metric
open scoped ContDiff

variable {D Q P : Type} [NormedAddCommGroup D] [NormedAddCommGroup Q]
  [NormedAddCommGroup P] [NormedSpace ℝ D] [NormedSpace ℝ Q] [NormedSpace ℝ P]
  {r s L ρ : ℝ}

structure Squeeze (r : ℝ) (g : Diff (Space D Q P)) : Prop where
  narrow : ∀ z : Space D Q P, (g • z).1 = z.1
  passive : ∀ z : Space D Q P, (g • z).2.2 = z.2.2
  nonexp : ∀ z : Space D Q P, ‖(g • z).2.1‖ ≤ ‖z.2.1‖
  fixed : ∀ z : Space D Q P, ‖z.2.1‖ ≤ r → g • z = z

variable {g h : Diff (Space D Q P)}

lemma Squeeze.norm (hg : Squeeze r g) (z : Space D Q P) : ‖g • z‖ ≤ ‖z‖ := by
  simp only [Prod.norm_def,hg.narrow,hg.passive]
  exact max_le_max le_rfl (max_le_max (hg.nonexp _) le_rfl)

lemma Squeeze.mul (hg : Squeeze r g) (hh : Squeeze r h) : Squeeze r (g*h) where
  narrow z := by rw [mul_smul,hg.narrow,hh.narrow]
  passive z := by rw [mul_smul,hg.passive,hh.passive]
  nonexp z := by rw [mul_smul];exact (hg.nonexp _).trans (hh.nonexp _)
  fixed z hz := by rw [mul_smul,hh.fixed z hz,hg.fixed z hz]

lemma Squeeze.pow (hg : Squeeze r g) (n : ℕ) : Squeeze r (g^n) := by
  induction n with
  | zero => rw [pow_zero];exact ⟨fun _ => rfl,fun _ => rfl,fun _ => le_rfl,fun _ _ => rfl⟩
  | succ n ih => rw [pow_succ];exact ih.mul hg

lemma Squeeze.iterate (hg : Squeeze r g) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hc : ∀ z : Space D Q P, ‖z‖ ≤ L → ‖(g • z).2.1‖ ≤ max s (ρ * ‖z.2.1‖)) (n : ℕ)
    {z : Space D Q P} (hz : ‖z‖ ≤ L) :
    ‖(g^n • z).2.1‖ ≤ max s (ρ^n * ‖z.2.1‖) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul,one_mul]; exact le_max_right ..
  | succ n ih =>
    rw [pow_succ',mul_smul,pow_succ',mul_assoc]
    apply (hc _ ((hg.pow n).norm z |>.trans hz)).trans
    apply max_le (le_max_left ..)
    apply (mul_le_mul_of_nonneg_left ih hρ).trans
    rw [mul_max_of_nonneg _ _ hρ]
    exact max_le ((mul_le_of_le_one_left hs hρ').trans (le_max_left ..)) (le_max_right ..)

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ P]

lemma small_linear_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → E} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    ∃ (δ : ℝ) (f : Diff E), 0 < δ ∧ δ < 1 ∧ ∀ z, f • z = z + δ • u z := by
  obtain ⟨C,hC,h⟩ := compact_size hu hs 1
  let δ := (1/2:ℝ)/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ < 1 := (div_lt_one (by positivity : 0 < C+1)).mpr (by linarith)
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.subset_closedBall (0:E)
  have ho (z : E) (hz : R < ‖z‖) : δ • u z = 0 := by
    have he : u z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz.not_ge (mem_closedBall_zero_iff.mp (hR h)))
    rw [he,smul_zero]
  have he (z : E) : ‖fderiv ℝ (δ • u) z‖ ≤ 1/2 := by
    rw [fderiv_const_smul (hu.differentiable (by simp) _),norm_smul,Real.norm_of_nonneg hδ.le]
    have h₁ : ‖fderiv ℝ u z‖ ≤ C := by simpa only [norm_iteratedFDeriv_one] using h z 1 le_rfl
    apply (mul_le_mul_of_nonneg_left (h₁.trans (le_add_of_nonneg_right zero_le_one)) hδ.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity : C+1 ≠ 0)
  obtain ⟨g,_,hg⟩ := AffinePlot.single_shift (contDiff_const.smul hu) ho he
  exact ⟨δ,g,hδ,hd,hg⟩

end HaefligerThurston.ThinArray
