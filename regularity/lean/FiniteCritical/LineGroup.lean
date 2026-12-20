import FiniteCritical.ComponentPaths
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Compactly supported finite-order diffeomorphisms of the real line

There is no orientation condition in the definition. Compact support
forces orientation preservation. Regularity of the inverse then makes
the derivative strictly positive, even for large displacements.
-/

noncomputable section
namespace Critical.Line

open Equiv Metric Set
open scoped ContDiff unitInterval

structure Member (r : ℕ) (f : Perm ℝ) : Prop where
  supp : ∃ R : ℝ, Shift.Supported (closedBall (0:ℝ) R) f
  regular : ContDiff ℝ r (f : ℝ → ℝ)
  back : ContDiff ℝ r (f.symm : ℝ → ℝ)

def compactGroup (r : ℕ) : Subgroup (Perm ℝ) where
  carrier := {f | Member r f}
  one_mem' := ⟨⟨0,Shift.Supported.one _⟩,contDiff_id,contDiff_id⟩
  mul_mem' {f g} hf hg := by
    change Member r f at hf
    change Member r g at hg
    obtain ⟨R,hR⟩ := hf.supp
    obtain ⟨S,hS⟩ := hg.supp
    exact ⟨⟨max R S,(hR.mono (closedBall_subset_closedBall (le_max_left _ _))).mul
      (hS.mono (closedBall_subset_closedBall (le_max_right _ _)))⟩,
      hf.regular.comp hg.regular,hg.back.comp hf.back⟩
  inv_mem' {f} hf := by
    change Member r f at hf
    obtain ⟨R,hR⟩ := hf.supp
    exact ⟨⟨R,hR.inv⟩,hf.back,hf.regular⟩

variable {r : ℕ} {f g : Perm ℝ}

/-- The ball-support formulation is equivalent to compact support of
the displacement. Neither orientation nor isotopy is assumed. -/
theorem mem_iff :
    f ∈ compactGroup r ↔ HasCompactSupport ((f : ℝ → ℝ) - id) ∧
      ContDiff ℝ r (f : ℝ → ℝ) ∧ ContDiff ℝ r (f.symm : ℝ → ℝ) := by
  change Member r f ↔ _
  constructor
  · rintro ⟨⟨R,hR⟩,h,h'⟩
    exact ⟨HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R)
      (fun x hx => sub_eq_zero.mpr (hR x hx)),h,h'⟩
  · rintro ⟨hc,h,h'⟩
    obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall (0:ℝ)
    refine ⟨⟨R,?_⟩,h,h'⟩
    intro x hx
    have he : ((f : ℝ → ℝ) - id : ℝ → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun t => hx (hR t))
    exact sub_eq_zero.mp he

theorem Member.increasing (h : Member r f) : StrictMono f := by
  rcases h.regular.continuous.strictMono_of_inj f.injective with hm | ha
  · exact hm
  obtain ⟨R,hR⟩ := h.supp
  have hfix (x : ℝ) (hx : R < x) : f x = x := hR x (by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
    exact not_le.mpr (hx.trans_le (le_abs_self _)))
  have he := ha (show R+1 < R+2 by linarith)
  rw [hfix _ (by linarith),hfix _ (by linarith)] at he
  linarith

theorem Member.deriv_pos (h : Member r f) (hr : 1 ≤ r) (x : ℝ) :
    0 < deriv f x := by
  have h1 := (Calculus.lower h.regular hr).differentiable (by simp)
  have h2 := (Calculus.lower h.back hr).differentiable (by simp)
  have hd := (h2 (f x)).hasDerivAt.comp x (h1 x).hasDerivAt
  rw [show f.symm ∘ f = id from funext f.symm_apply_apply] at hd
  have hprod := hd.unique (hasDerivAt_id x)
  apply lt_of_le_of_ne h.increasing.monotone.deriv_nonneg
  intro e
  rw [← e, mul_zero] at hprod
  exact zero_ne_one hprod

private theorem surjective_fixed {u : ℝ → ℝ} (hu : Continuous u) {R : ℝ}
    (h : ∀ x ∉ closedBall (0:ℝ) R, u x = x) :
    Function.Surjective u := by
  intro y
  let B := |R| + |y| + 1
  have hb : 0 < B := by unfold B; positivity
  have hR : R < B := by unfold B; linarith [le_abs_self R, abs_nonneg y]
  have h1 := h (-B) (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos hb]; linarith)
  have h2 := h B (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos hb]; linarith)
  have hy : y ∈ Icc (u (-B)) (u B) := by
    rw [h1, h2, mem_Icc]
    unfold B
    constructor <;> linarith [abs_nonneg R,le_abs_self y,neg_le_abs y]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by linarith : -B ≤ B) hu.continuousOn hy
  exact ⟨x,hx⟩

/-- Promote a positive-derivative function with compact support of its
displacement to an actual permutation with a regular inverse. -/
theorem regular_perm (hr : 1 ≤ r) {u : ℝ → ℝ} (hu : ContDiff ℝ r u)
    (hd : ∀ x, 0 < deriv u x) {R : ℝ} (h : ∀ x ∉ closedBall (0:ℝ) R, u x = x) :
    ∃ p : Perm ℝ, (p : ℝ → ℝ) = u ∧ ContDiff ℝ r (p.symm : ℝ → ℝ) := by
  let e := (strictMono_of_deriv_pos hd).orderIsoOfSurjective u
    (surjective_fixed hu.continuous h)
  let H := e.toHomeomorph
  have hf := (Calculus.lower hu hr).differentiable (by simp)
  exact ⟨H.toEquiv,rfl,H.contDiff_symm_deriv (fun x => (hd x).ne')
    (fun x => (hf x).hasDerivAt) hu⟩

end Critical.Line
