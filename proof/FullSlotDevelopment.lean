import FullSlotPacketBoundary
import DevelopmentShuffle

/-!
# The actual signed shuffle equals the development operator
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
    {a : ThinArray.Weight I} (u : Actor a X Y r)

lemma shared_eq : combined u = u.sharedSigned := by
  apply AddMonoidHom.ext
  intro z
  apply on_gen (M:=X.modelOf a)
  intro k x
  rw [combined_gen,Actor.sharedSigned,AddMonoidHom.comp_apply,u.shared_gen,Actor.shared,
    Placement.Linear.draw_target]
  rfl

theorem combined_evaluation (z : X.chains a) :
    (Y.full a).evaluate (combined u z) = u.along ((X.full a).evaluate z) := by
  rw [shared_eq]
  exact u.along_evaluation z

theorem combined_signed {z : X.chains a}
    (h : z ∈ (_root_.HaefligerThurston.Vertical.normalized (X.full a).tests).fit n) :
    combined u z ∈ (_root_.HaefligerThurston.Vertical.normalized (Y.full a).tests).fit (r+n) := by
  rw [shared_eq]
  exact u.simultaneous h.1

end HaefligerThurston.Development.Shift
