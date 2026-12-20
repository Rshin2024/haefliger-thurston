import EvaluationTime
/-!
# Spatial derivatives of smoothly varying pullbacks

The only analytic interchange needed for time expansion is symmetry of
second derivatives, applied to smooth real-valued functions on ℝ × ℝⁿ.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def K (ι : Type) [Fintype ι] (a : ℝ) : Fun ι :=
  ⟨fun _ => a, show ContDiff ℝ ∞ (fun _ : Space ι => a) from contDiff_const⟩

omit [DecidableEq ι] in
@[simp] theorem value_K (a : ℝ) (x : Space ι) : value x (K ι a) = a := rfl

theorem K_flat (a : ℝ) : Flat (Smooth.chart ι) (K ι a) := by
  intro i; apply Subtype.ext; funext x
  change fderiv ℝ (fun _ : Space ι => a) x (unit i) = (0:ℝ)
  rw [fderiv_fun_const]; rfl

section linear
variable {A : Type} [CommRing A] [Algebra ℚ A] {C : Chart ι A}
omit [Fintype ι]
def wordMap (C : Chart ι A) (l : List ι) : A →ₗ[ℚ] A where
  toFun := partials C l
  map_add' := by
    intro x y
    induction l with
    | nil => rfl
    | cons i l ih => rw [partials, ih, map_add, partials, partials]
  map_smul' := by
    intro q x
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [partials, ih, partials]
      exact map_smul (C.d i).toLinearMap q _

theorem word_mul {z : A} (h : Flat C z) (l : List ι) (f : A) :
    wordMap C l (z*f) = z * wordMap C l f := by
  change partials C l _ = z * partials C l _
  induction l with
  | nil => rfl
  | cons i l ih => rw [partials, ih, Derivation.leibniz, h, partials];simp
theorem Flat.pow {z : A} (h : Flat C z) (k : ℕ) : Flat C (z^k) := by
  intro i; rw [Derivation.leibniz_pow, h]; simp
end linear

def joint (F : ℝ → Fun ι) (p : ℝ × Space ι) := value p.2 (F p.1)

def step (F : ℝ × Space ι → ℝ) (v : ℝ × Space ι) (p : ℝ × Space ι) :=
  fderiv ℝ F p v

variable {F G : ℝ → Fun ι} {f : ℝ × Space ι → ℝ}
omit [DecidableEq ι] in
lemma step_smooth (hf : ContDiff ℝ ∞ f) (v : ℝ × Space ι) :
    ContDiff ℝ ∞ (step f v) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

omit [DecidableEq ι] in
lemma step_step (hf : ContDiff ℝ ∞ f) (v w p : ℝ × Space ι) :
    step (step f v) w p = fderiv ℝ (fderiv ℝ f) p w v := by
  unfold step
  have hd := (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) p
  rw [fderiv_clm_apply (u:=fun _ => v) hd (differentiableAt_const _), fderiv_fun_const]
  simp

omit [DecidableEq ι] in
lemma step_comm (hf : ContDiff ℝ ∞ f) (v w : ℝ × Space ι) :
    step (step f v) w = step (step f w) v := by
  funext p
  rw [step_step hf, step_step hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

omit [DecidableEq ι] in
lemma time_step (hf : ContDiff ℝ ∞ (joint F)) (s : ℝ) (x : Space ι) :
    HasDerivAt (fun t => value x (F t)) (step (joint F) (1,0) (s,x)) s := by
  have h := (hf.differentiable (by simp) (s,x)).hasFDerivAt
  exact (h.comp s (hasFDerivAt_prodMk_left s x)).hasDerivAt

lemma space_step (hf : ContDiff ℝ ∞ (joint F)) (i : ι) :
    joint (fun t => (Smooth.chart ι).d i (F t)) = step (joint F) (0, unit i) := by
  funext p
  have h := (hf.differentiable (by simp) p).hasFDerivAt
  have e : HasFDerivAt (F p.1).val
      ((fderiv ℝ (joint F) p).comp (ContinuousLinearMap.inr ℝ ℝ (Space ι))) p.2 :=
    h.comp (f:=fun y => (p.1, y)) p.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) p.1 p.2)
  change fderiv ℝ (F p.1).val p.2 (unit i) = _
  rw [e.fderiv]; rfl

lemma mixed_smooth (hf : ContDiff ℝ ∞ (joint F)) (l : List ι) :
    ContDiff ℝ ∞ (joint (fun t => wordMap (Smooth.chart ι) l (F t))) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    rw [show (fun t => wordMap (Smooth.chart ι) (i::l) (F t)) =
      (fun t => (Smooth.chart ι).d i (wordMap (Smooth.chart ι) l (F t))) from rfl, space_step ih]
    exact step_smooth ih _

/-- A time derivative formula survives an arbitrary spatial derivative
word. No derivatives with respect to the displacement scale occur. -/
theorem mixed_derivative (hf : ContDiff ℝ ∞ (joint F)) (hg : ContDiff ℝ ∞ (joint G))
    (h : ∀ s x, HasDerivAt (fun t => value x (F t)) (value x (G s)) s) (l : List ι)
    (s : ℝ) (x : Space ι) :
    HasDerivAt (fun t => value x (wordMap (Smooth.chart ι) l (F t)))
      (value x (wordMap (Smooth.chart ι) l (G s))) s := by
  have e : step (joint F) (1,0) = joint G := by
    funext p
    exact (time_step hf p.1 p.2).unique (h p.1 p.2)
  have he : step (joint (fun t => wordMap (Smooth.chart ι) l (F t))) (1,0) =
      joint (fun t => wordMap (Smooth.chart ι) l (G t)) := by
    induction l with
    | nil => exact e
    | cons i l ih =>
      change step (joint (fun t => (Smooth.chart ι).d i (wordMap (Smooth.chart ι) l (F t)))) _ =
        joint (fun t => (Smooth.chart ι).d i (wordMap (Smooth.chart ι) l (G t)))
      rw [space_step (mixed_smooth hf l), space_step (mixed_smooth hg l),
          step_comm (mixed_smooth hf l), ih]
  exact (time_step (mixed_smooth hf l) s x).congr_deriv (congrFun he (s,x))

end HaefligerThurston.Evaluation
