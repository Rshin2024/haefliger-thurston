import FiniteCritical.RapidCompact
import Mathlib.Tactic.FieldSimp

/-! Uniform jet bounds by supremum. The range includes order zero. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open Filter Metric
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {n : ℕ} {C : ℝ}

def jet (f : E → F) (n : ℕ) := ⨆ x, ‖iteratedFDeriv ℝ n f x‖
def BoundedJets (f : E → F) := ∀ n, ∃ c, Size f n c

lemma Size.jet_le (h : Size f n C) : jet f n ≤ C :=
  ciSup_le (fun x => h x n le_rfl)

lemma BoundedJets.next (h : BoundedJets f) : BoundedJets (fderiv ℝ f) := by
  intro m
  obtain ⟨b,hb⟩ := h (m+1)
  exact ⟨_,fun x => (hb x).next⟩

lemma BoundedJets.le (h : BoundedJets f) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ jet f n := by
  obtain ⟨c,hc⟩ := h n
  exact le_ciSup (f:=fun y => ‖iteratedFDeriv ℝ n f y‖)
    (show BddAbove _ from ⟨c,by rintro _ ⟨z,rfl⟩;exact hc z n le_rfl⟩) x

lemma BoundedJets.nn (h : BoundedJets f) (n : ℕ) : 0 ≤ jet f n :=
  (norm_nonneg _).trans (h.le n 0)

lemma BoundedJets.val (h : BoundedJets f) (x : E) : ‖f x‖ ≤ jet f 0 := by
  simpa only [norm_iteratedFDeriv_zero] using h.le 0 x

lemma jet_next (f : E → F) (n : ℕ) : jet (fderiv ℝ f) n = jet f (n+1) := by
  unfold jet
  simp_rw [norm_iteratedFDeriv_fderiv]

lemma BoundedJets.first (h : BoundedJets f) (x : E) : ‖fderiv ℝ f x‖ ≤ jet f 1 := by
  rw [←jet_next]
  exact h.next.val x

lemma jet_first_le (h : ∀ x, ‖fderiv ℝ f x‖ ≤ C) : jet f 1 ≤ C := by
  rw [←jet_next]
  apply ciSup_le
  intro x
  rw [norm_iteratedFDeriv_zero]
  exact h x

lemma BoundedJets.taylor (b : BoundedJets f) (h : ContDiff ℝ ∞ f)
    (x y : E) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ jet f 2 * ‖y-x‖ * ‖y-x‖ := by
  have hd := h.fderiv_right (m:=∞) (by simp)
  have hb (z : E) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ jet f 2 := by
    rw [←jet_next]
    exact b.next.first z
  refine (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => h.differentiable (by simp) z) ?_
    (mem_closedBall_self (norm_nonneg _)) (by simp [mem_closedBall,dist_eq_norm])
  intro z hz
  have e : ‖z-x‖ ≤ ‖y-x‖ := by simpa [mem_closedBall,dist_eq_norm] using hz
  exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hd.differentiable (by simp) p) (fun p _ => hb p)
    (Set.mem_univ x) (Set.mem_univ z)).trans (mul_le_mul_of_nonneg_left e (b.nn _))

theorem adjacent (b : BoundedJets f) (h : ContDiff ℝ ∞ f) {d : ℝ} (hd : 0 < d) :
    jet f 1 * d ≤ 2 * jet f 0 + jet f 2 * d^2 := by
  apply (le_div_iff₀ hd).mp
  apply jet_first_le
  intro x
  have h₀ := b.nn 0
  have h₂ := b.nn 2
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply (le_div_iff₀ hd).mpr
  let y := x + d • v
  have he : y-x = d • v := add_sub_cancel_left _ _
  have e : ‖y-x‖ = d := by rw [he,norm_smul,Real.norm_of_nonneg hd.le,hv,mul_one]
  have r := b.taylor h x y
  rw [e] at r
  have e' : ‖fderiv ℝ f x v‖ * d = ‖fderiv ℝ f x (y-x)‖ := by
    rw [he,map_smul,norm_smul,Real.norm_of_nonneg hd.le,mul_comm]
  rw [e']
  have z := norm_sub_le (f y - f x) (f y - f x - fderiv ℝ f x (y-x))
  rw [sub_sub_cancel] at z
  have q := (norm_sub_le (f y) (f x)).trans (add_le_add (b.val y) (b.val x))
  nlinarith

end FiniteOrderTools.Rapid
