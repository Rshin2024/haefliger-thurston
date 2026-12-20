import FullSlotPacketTotal
import DevelopmentFire

/-!
# Pointwise agreement of the two signed shuffle formulas
-/

noncomputable section
namespace HaefligerThurston.Development.Shift
open Smooth Fourier AffinePlot
open Refinement Refinement.Tuples Diagram
open Fourier.Vertical
open scoped Classical Diagram
open Placement.Linear.Model

variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X Y : Stage ι I} {n m r : ℕ}
    {a : ThinArray.Weight I} (u : Actor a X Y r) (i : I)

omit [DecidableEq ι] in
lemma terms_project {x : FinPlot ι n} (h : Fits X x) (z : Raw (Grid r n)) :
    terms u i h z = _root_.HaefligerThurston.Vertical.project (Finite.space ι)
      (u.drawPairs i h z) := by
  rw [Actor.drawPairs,Placement.Linear.draw_target]
  rfl

omit [DecidableEq ι] in
theorem fire_eq_follow : fire u i = u.follow i := by
  apply AddMonoidHom.ext
  intro z
  apply on_gen (M:=Finite.space ι)
  intro n x
  by_cases h : Fits X x
  · rw [fire_gen u i h,terms_project,Actor.follow,AddMonoidHom.comp_apply,
      u.rawFollow_gen i h]
    rfl
  rw [fire,extend_gen,dite_eq_right h,Actor.follow,AddMonoidHom.comp_apply,
    Actor.rawFollow,extend_gen,dite_eq_right h,map_zero]

omit [DecidableEq ι] in
theorem arrays_eq_along : arrays u = u.along := by
  apply AddMonoidHom.ext
  intro z
  funext j
  exact DFunLike.congr_fun (fire_eq_follow u j) (z j)

end HaefligerThurston.Development.Shift
