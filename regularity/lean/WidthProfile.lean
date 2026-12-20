import WidthPhase

/-! A smooth profile constant off [0,1] and all the derivative bounds
on its composition with the transition phase. -/
noncomputable section
namespace HaefligerThurston.Width
open Filter Topology Metric
open scoped ContDiff

structure Profile where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  left : ∃ a, ∀ x < 0, f x = a
  right : ∃ b, ∀ x > 1, f x = b

namespace Profile
variable (p : Profile)

lemma bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |p.f x| ≤ C := by
  obtain ⟨a,ha⟩ := p.left
  obtain ⟨b,hb⟩ := p.right
  obtain ⟨c,hc⟩ := isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.exists_bound_of_continuousOn
    p.smooth.continuous.continuousOn
  refine ⟨max (max |a| |b|) c,(abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x
  by_cases h : x < 0
  · rw [ha x h];exact (le_max_left _ _).trans (le_max_left _ _)
  by_cases k : 1 < x
  · rw [hb x k];exact (le_max_right _ _).trans (le_max_left _ _)
  rw [←Real.norm_eq_abs]
  exact (hc x ⟨le_of_not_gt h,le_of_not_gt k⟩).trans (le_max_right _ _)

def next : Profile where
  f := deriv p.f
  smooth := (contDiff_infty_iff_deriv.mp p.smooth).2
  left := by
    obtain ⟨a,ha⟩ := p.left
    refine ⟨0,fun x hx => ?_⟩
    have h : p.f =ᶠ[𝓝 x] fun _ => a := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact ha y hy
    rw [h.deriv_eq,deriv_const]
  right := by
    obtain ⟨a,ha⟩ := p.right
    refine ⟨0,fun x hx => ?_⟩
    have h : p.f =ᶠ[𝓝 x] fun _ => a := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ha y hy
    rw [h.deriv_eq,deriv_const]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def applyTo (u : Family ι) : Family ι := fun b =>
  ⟨p.f ∘ (u b).val,p.smooth.comp (Smooth.smooth _)⟩

lemma d_apply (u : Family ι) (j : ι) :
    (base ι).d j (p.applyTo u) = p.next.applyTo u * (base ι).d j u := by
  funext b
  apply Subtype.ext;funext x
  let h := (contDiff_infty_iff_deriv.mp p.smooth).1
  have eq := ((h _).hasDerivAt.comp_hasFDerivAt x (Smooth.diff (u b) x).hasFDerivAt).fderiv
  change fderiv ℝ (p.f ∘ (u b).val) x (Smooth.unit j) =
    deriv p.f ((u b).val x) * fderiv ℝ (u b).val x (Smooth.unit j)
  rw [eq];rfl

omit [DecidableEq ι] in
lemma bound (u : Family ι) : Bound 0 (p.applyTo u) := by
  intro K _
  obtain ⟨c,hc,h⟩ := p.bounded
  refine ⟨c,hc,fun b x _ => ?_⟩
  rw [pow_zero,mul_one]
  exact h ((u b).val x)

theorem growth (u : Family ι) (hu : ∀ i, Growth 1 ((base ι).d i u)) :
    Growth 0 (p.applyTo u) := by
  intro n
  induction n generalizing p with
  | zero => exact p.bound u
  | succ n ih =>
    rw [UpTo]
    refine ⟨p.bound u, fun i => ?_⟩
    rw [d_apply]
    exact (ih p.next).mul (hu i n)
end Profile

def transition : Profile where
  f := Real.smoothTransition
  smooth := Real.smoothTransition.contDiff
  left := ⟨0,fun _ h => Real.smoothTransition.zero_of_nonpos h.le⟩
  right := ⟨1,fun _ h => Real.smoothTransition.one_of_one_le h.le⟩

def cutoff (ι : Type) [Fintype ι] [DecidableEq ι] {s t : ℝ} (h : s<t) : Ring ι :=
  ⟨transition.applyTo (phase ι s t),0,transition.growth _ (phase_growth h)⟩

end HaefligerThurston.Width
