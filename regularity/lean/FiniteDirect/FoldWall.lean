import FiniteDirect.Order
import FiniteDirect.FoldSimplex
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Spatial cutoffs around finitely many walls strictly between two prescribed
levels of a coordinate. Only one can take a nonzero value at a point. -/
noncomputable section
namespace FiniteTransport.Box.Fold
open scoped ContDiff Topology
open Filter Set

variable {N n : ℕ} {r : Fin n} {lo hi : ℝ}

structure Walls (N : ℕ) (r : Fin n) (lo hi : ℝ) where
  level : Fin N → ℝ
  bounds : ∀ a, level a ∈ Ioo lo hi
  gate : Fin N → E n → ℝ
  smooth : ∀ a, ContDiff ℝ ∞ (gate a)
  range : ∀ a x, gate a x ∈ Icc (0:ℝ) 1
  apart : ∀ x a b, gate a x ≠ 0 → gate b x ≠ 0 → a = b
  full : ∀ a x, x r = level a → ∀ᶠ y in 𝓝 x, gate a y = 1

namespace Walls

private def center (a : Fin N) : ℝ := (a.val : ℝ)+1

private def coord (lo w : ℝ) (r : Fin n) (x : E n) := (x r - lo)/w

private def window (lo w : ℝ) (r : Fin n) (a : Fin N) (x : E n) :=
  2 - 9 * (coord lo w r x - center a)^2

private lemma win_smooth (lo w : ℝ) (r : Fin n) (a : Fin N) :
    ContDiff ℝ ∞ (window lo w r a) := by
  have hc : ContDiff ℝ ∞ (coord lo w r) := by
    unfold coord
    simp only [div_eq_mul_inv]
    exact ((contDiff_piLp_apply 2).sub contDiff_const).mul contDiff_const
  exact contDiff_const.sub (contDiff_const.mul ((hc.sub contDiff_const).pow 2))

private lemma gap (a b : Fin N) (y : ℝ) (ha : 0 < 2 - 9 * (y - center a)^2)
    (hb : 0 < 2 - 9 * (y - center b)^2) : a = b := by
  have h : ((a.val : ℝ) - b.val)^2 < 1 := by
    unfold center at ha hb
    nlinarith [sq_nonneg (2*y-(a.val:ℝ)-b.val-2)]
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with ha'|e|hb'
  · have h' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast ha'
    nlinarith
  · exact e
  have h' : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast hb'
  nlinarith

theorem exists_walls (N : ℕ) (r : Fin n) (h : lo < hi) : Nonempty (Walls N r lo hi) := by
  let w := (hi-lo) / (N+1 : ℝ)
  have hw : 0 < w := div_pos (sub_pos.mpr h) (by positivity)
  refine ⟨fun a => lo+w*center a, ?_, fun a x => Real.smoothTransition (window lo w r a x),
    fun a => Real.smoothTransition.contDiff.comp (win_smooth lo w r a),
    fun _ _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro a
    have he : w * ((N:ℝ)+1) = hi-lo := div_mul_cancel₀ _ (by positivity)
    have hc : center a < (N:ℝ)+1 := by unfold center; exact_mod_cast Nat.add_lt_add_right a.isLt 1
    exact ⟨lt_add_of_pos_right _ (mul_pos hw (by unfold center; positivity)),
      by linarith [mul_lt_mul_of_pos_left hc hw]⟩
  · intro x a b ha hb
    apply gap a b (coord lo w r x)
    · exact lt_of_not_ge fun e => ha (Real.smoothTransition.zero_of_nonpos e)
    exact lt_of_not_ge fun e => hb (Real.smoothTransition.zero_of_nonpos e)
  intro a x hx
  have hg : 1 < window lo w r a x := by
    rw [window,coord,hx,add_sub_cancel_left,mul_div_cancel_left₀ _ hw.ne',sub_self]
    norm_num
  filter_upwards [(win_smooth lo w r a).continuous.continuousAt.eventually
    (lt_mem_nhds hg)] with y hy
  exact Real.smoothTransition.one_of_one_le (le_of_lt hy)

variable (W : Walls N r lo hi)

lemma gate_sum (a : Fin N) {x : E n} (ha : W.gate a x ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Fin N → F) :
    (∑ b, W.gate b x • v b) = W.gate a x • v a := by
  apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
  intro b _ hb
  have he : W.gate b x = 0 := by
    by_contra hn
    exact hb (W.apart x b a hn ha)
  rw [he,zero_smul]

lemma bound {K : Set (E n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, (∑ a, ‖fderiv ℝ (W.gate a) x‖) ≤ C := by
  let f := fun x => ∑ a, ‖fderiv ℝ (W.gate a) x‖
  have hf : Continuous f :=
    continuous_finsetSum _ fun a _ => ((W.smooth a).continuous_fderiv (by simp)).norm
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := f) hf.continuousOn
  refine ⟨|C|+1,by positivity,fun x hx => ?_⟩
  exact (le_abs_self (f x)).trans ((hC x hx).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))

end Walls
end FiniteTransport.Box.Fold
