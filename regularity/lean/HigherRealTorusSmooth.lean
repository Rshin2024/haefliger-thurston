import HigherRealTorusCut

/-!
# Smoothing periodic fields to arbitrary order

On a neighborhood of each point the compact and unrestricted filters
agree. A single fixed translated cutoff thus transfers both the
approximation and the derivative gain to periodic fields.
-/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Prefix.Phase Prefix.Torus Post Rapid Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {F : Prefix.Torus.Field ι} {r j m : ℕ} {B : ℝ}

def smoothen (m : ℕ) (u : Width.Param) (F : Prefix.Torus.Field ι) :=
  (Post.device (Space ι)).filterMap m u F

theorem smoothen_regular (m : ℕ) (u : Width.Param) (hf : Prefix.Torus.Regular F) :
    Prefix.Torus.Regular (smoothen m u F) := by
  let D := Post.device (Space ι)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · exact (D.smooth_reg (trunc_smooth x hf.smooth) (trunc_within _ _) m u).1.contDiffAt
      |>.congr_of_eventuallyEq (trunc_filter D m u x F).symm
  · exact fun v => D.filter_period (hf.per v) m u

theorem smoothen_error (u : Width.Param) (hf : Prefix.Torus.Regular F)
    (h : Rapid.Size F (r+m) B) :
    Rapid.Size (F - smoothen m u F) r (u.val^m * (clipCost ι (r+m)*B)) := by
  let D := Post.device (Space ι)
  intro x i hi
  have he := (trunc_germ x F).sub (trunc_filter D m u x F)
  rw [show smoothen m u F = D.filterMap m u F from rfl,← (he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact D.accuracy (trunc_smooth x hf.smooth) (trunc_within _ _) (trunc_size x hf.smooth h) u x i hi

def smoothingCost (ι : Type) [Fintype ι] (m r j : ℕ) :=
  (Post.device (Space ι)).cost m j * clipCost ι r

lemma smoothing_nn (ι : Type) [Fintype ι] (m r j : ℕ) : 0 ≤ smoothingCost ι m r j :=
  mul_nonneg (Post.Device.cost_nn ..) (clip_nn _ _)

theorem smoothen_gain (u : Width.Param) (hf : Prefix.Torus.Regular F)
    (h : Rapid.Size F r B) (m j : ℕ) :
    Rapid.Size (smoothen m u F) (r+j) (smoothingCost ι m r j * u.val⁻¹^j * B) := by
  let D := Post.device (Space ι)
  intro x i hi
  rw [show smoothen m u F = D.filterMap m u F from rfl,
    ← ((trunc_filter D m u x F).iteratedFDeriv ℝ i).eq_of_nhds]
  apply (D.gain_bound (trunc_smooth x hf.smooth) (trunc_within _ _)
    (trunc_size x hf.smooth h) m j u x i hi).trans_eq
  unfold smoothingCost D
  ring

namespace Batch
variable (U : Batch ι j) (m : ℕ) (t : Width.Param)

def filtered : Batch ι j where
  v a := smoothen m t (U.v a)
  ok a := smoothen_regular _ _ (U.ok a)

lemma gain (h : U.Size r B) (l : ℕ) :
    (U.filtered m t).Size (r+l) (smoothingCost ι m r l * t.val⁻¹^l * B) :=
  fun a => smoothen_gain t (U.ok a) (h a) m l

lemma low (h : U.Size r B) :
    (U.filtered m t).Size r (smoothingCost ι m r 0 * B) := by
  simpa only [Nat.add_zero,pow_zero,mul_one] using U.gain m t h 0

lemma error (h : U.Size (r+m) B) (i : Fin j) :
    Rapid.Size ((U.filtered m t).v i - U.v i) r (t.val^m * (clipCost ι (r+m)*B)) := by
  have he := smoothen_error t (U.ok i) (h i)
  rw [← neg_sub]
  intro x k hk
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact he _ _ hk

end Batch
end HaefligerThurston.TorusCalc
