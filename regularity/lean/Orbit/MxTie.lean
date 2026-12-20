import Orbit.MxSpace
import Orbit.MxNearLimit

/-! Tied anchors determine the same full mark. -/
noncomputable section
namespace HTOrbit.Mx
open MeasureTheory

variable {d : Shape} {G : Type} [Group G] {C : G → ℝ}

theorem field_cancel {A B H : Matrix d} (hp : 0 < H.det) (h : A * H = B * H) : A = B := by
  have hu : IsUnit H.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hp.ne')
  have e : A.toLinearMap = B.toLinearMap := hu.mul_right_cancel
    (show A.toLinearMap * H.toLinearMap = B.toLinearMap * H.toLinearMap from
      congrArg ContinuousLinearMap.toLinearMap h)
  exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun e v)

theorem tied_act (y : Space d C)
    (he : Equivalence fun b c => close b c y = 1)
    (hl : ∀ g b c, close (g*b) (g*c) y = 1 ↔ close b c y = 1)
    (hb : ∀ g h, close g h y = 0 ∨ close g h y = 1)
    (hA : ∀ b c, close b c y = 1 → field b y = field c y)
    (hB : ∀ b c, close b c y = 1 → bump b y = bump c y)
    (hpos : ∀ g, 0 < (field g y).det)
    (hmul : ∀ g h, field (g*h) y = field g (act h y) * field h y)
    (b c : G) (h : close b c y = 1) : act b y = act c y := by
  refine ext ?_ ?_ ?_
  · intro g
    rw [bump_shift, bump_shift]
    exact hB _ _ ((hl g b c).mpr h)
  · intro i g
    rw [← act_mul, ← act_mul]
    apply field_cancel (hpos (g*b))
    have hg := (hl g b c).mpr h
    rw [← hmul i (g*b), hA _ _ hg, ← hmul i (g*c)]
    exact hA _ _ ((hl i _ _).mpr hg)
  · intro i g
    rw [close_shift, close_shift]
    exact tie_tag (fun k l => close k l y) he hl hb h i g

end HTOrbit.Mx
