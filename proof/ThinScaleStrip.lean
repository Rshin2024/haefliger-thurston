import ThinScaleStable

/-!
# The full transformation in a one-direction strip

For actual bounded families of projected cycles the transformed chain
uses (x,y) ↦ (d x + η(y),h₁(y)) at each slot, with no finite discard
and no chart-dependent residual term.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Placement.Linear

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {d : I → ℝ} {u : I → ℝ → Equiv.Perm P} {η : I → P → ℝ} {p : ℕ}

def realDirection (a : Weight I) : Direction a ℝ where
  vector := 1
  unit := norm_one
  level _ := ContinuousLinearMap.id ℝ ℝ
  split _ := rfl
  bound := Moderate.const _ (norm_nonneg _)

lemma real_scale (h : Positive a d) (i : I) (z : ℝ × P) :
    ((realDirection a).scale h P i).perm z = (d i*z.1,z.2) := by
  rw [Direction.scale_apply]
  apply Prod.ext
  · change z.1 + ((d i-1)*z.1)*1 = _
    ring
  · simp

structure StripMotion (a : Weight I) (d : I → ℝ) (η : I → P → ℝ)
    (u : I → ℝ → Equiv.Perm P) : Prop where
  factor : Positive a d
  translation : LocalRapid a.val η
  passive : Passive a u

namespace StripMotion

variable (h : StripMotion a d η u)

def frame (h : StripMotion a d η u) (i : I) : Spatial (ℝ × P) :=
  (h.passive.endpoint ℝ i).after ((h.translation.shift 1 i).after
    ((realDirection a).scale h.factor P i))

theorem frame_apply (i : I) (z : ℝ × P) :
    (h.frame i).perm z = (d i * z.1 + η i z.2,u i 1 z.2) := by
  change (h.passive.endpoint ℝ i).perm
    ((h.translation.shift 1 i).perm (((realDirection a).scale h.factor P i).perm z)) = _
  rw [real_scale,h.translation.shift_at]
  rfl

variable [FiniteDimensional ℝ P]
  {Y : Type} [AddCommGroup Y] {Z : Assembly.Complex Y}

theorem stable (low : ∀ b : Weight I, Lower b ℝ P (p+1)) :
    Stable a (p+1) h.frame :=
  ((h.passive.motion ℝ).stable (h.passive.smooth_invariance low)).after
    ((h.translation.shift_small.motion.stable (h.translation.shift_smooth (low a))).after
      ((realDirection a).stable h.factor P low))

theorem stable_two : Stable a 2 h.frame := h.stable (fun b => below_two b ℝ P)

theorem placed (low : ∀ b : Weight I, Lower b ℝ P (p+1))
    (K : Assembly.Packing (slots a ℝ P) Z (p+1))
    (x y : (slots a ℝ P).Q.cycles (p+1))
    (e : ∀ i, y.val i = (h.frame i).ordinaryMap.linear (x.val i)) :
    K.value ((slots a ℝ P).Q.cls (p+1) y) = K.value ((slots a ℝ P).Q.cls (p+1) x) :=
  (h.stable low).placed_cycles K x y e

theorem placed_two (K : Assembly.Packing (slots a ℝ P) Z 2)
    (x y : (slots a ℝ P).Q.cycles 2)
    (e : ∀ i, y.val i = (h.frame i).ordinaryMap.linear (x.val i)) :
    K.value ((slots a ℝ P).Q.cls 2 y) = K.value ((slots a ℝ P).Q.cls 2 x) :=
  h.stable_two.placed_cycles K x y e

end StripMotion
end HaefligerThurston.ThinArray.Internal
