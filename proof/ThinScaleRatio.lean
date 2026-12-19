import ThinScalePositive

/-!
# A compact local chart for every moderate positive slope
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Real Set
open HaefligerThurston.ThinArray.Internal.Positive (clip clip_le)
open scoped ContDiff

variable {I : Type} {A : I → ℝ} {u v : I → Spatial ℝ} {a : Weight I} {d : I → ℝ}

def Spatial.after {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : Spatial E) : Spatial E where
  perm := g.perm.trans f.perm
  smooth := f.smooth.comp g.smooth
  inverse := g.inverse.comp f.inverse

namespace Line

structure Regular (A : I → ℝ) (u : I → Spatial ℝ) : Prop where
  direct : Jets A (fun _ => univ) (fun i => ⇑(u i).perm)
  inverse : Jets A (fun _ => univ) (fun i => ⇑(u i).perm.symm)

lemma Regular.rev (h : Regular A u) : Regular A (fun i => (u i).rev) :=
  ⟨h.inverse,h.direct⟩

lemma Regular.after (h : Regular A u) (k : Regular A v) (ha : ∀ i, 0 ≤ A i) :
    Regular A (fun i => (u i).after (v i)) :=
  ⟨h.direct.comp k.direct ha (fun _ _ _ => mem_univ _),
    k.inverse.comp h.inverse ha (fun _ _ _ => mem_univ _)⟩

lemma Regular.raise {B : I → ℝ} (h : Regular A u) (hb : ∀ i, 0 ≤ B i)
    (e : ∀ᶠ i in Filter.cofinite, A i ≤ B i) : Regular B u :=
  ⟨h.direct.raise hb e,h.inverse.raise hb e⟩

def factor (h : Positive a d) (i : I) : Spatial ℝ :=
  chart (h.clipped.pos i) (clip_le d i)

lemma regular_factor (h : Positive a d) : Regular a.val (factor h) :=
  ⟨chart_jets h.clipped (clip_le d),inverse_chart_jets h.clipped (clip_le d)⟩

def ratio (h : Positive a d) (i : I) : Spatial ℝ :=
  (factor h i).after (factor h.inv i).rev

lemma regular_ratio (h : Positive a d) : Regular a.val (ratio h) :=
  (regular_factor h).after (regular_factor h.inv).rev (fun i => (a.positive i).le)

lemma ratio_apply (h : Positive a d) (i : I) (x : ℝ) :
    (ratio h i).perm x = shrink (clip d i) ((factor h.inv i).perm.symm x) := rfl

lemma ratio_near (h : Positive a d) {i : I} {x : ℝ} (hx : |x| ≤ clip d⁻¹ i / 4) :
    (ratio h i).perm x = d i * x := by
  have hp := h.inv.clipped.pos i
  have hy : |x / clip d⁻¹ i| ≤ 1/4 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  have he : (factor h.inv i).perm.symm x = x / clip d⁻¹ i := by
    apply (factor h.inv i).perm.injective
    rw [Equiv.apply_symm_apply]
    change x = shrink (clip d⁻¹ i) _
    rw [shrink_near _ hy,mul_div_cancel₀ _ hp.ne']
  rw [ratio_apply,he,shrink_near _ hy,← h.ratio i]
  ring

lemma ratio_far (h : Positive a d) (i : I) {x : ℝ} (hx : 1/2 ≤ |x|) :
    (ratio h i).perm x = x := by
  have he : (factor h.inv i).perm.symm x = x :=
    (factor h.inv i).perm.symm_apply_eq.mpr (shrink_far _ hx).symm
  rw [ratio_apply,he,shrink_far _ hx]

lemma ratio_move (h : Positive a d) (i : I) (x : ℝ) :
    |(ratio h i).perm x - x| ≤ 1 := by
  by_cases hx : 1/2 ≤ |x|
  · rw [ratio_far h i hx,sub_self,abs_zero];exact zero_le_one
  have hy : |(ratio h i).perm x| < 1/2 := by
    by_contra! he
    have eq : (ratio h i).perm x = x := (ratio h i).perm.injective (ratio_far h i he)
    rw [eq] at he
    exact hx he
  exact (abs_sub _ _).trans (by linarith)

end Line
end HaefligerThurston.ThinArray.Internal
