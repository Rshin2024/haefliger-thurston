import FiniteDirect.Order
import FiniteDirect.ReadCutCover

/-!
# Ends of the reweighting homotopy

At time zero the derivative path is the cone determined by the original
frame. At time one the old block has disappeared entirely.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval
open Hur (S)

variable {m n : ℕ} {r : IX m → ℝ} {z : BGamma n}

lemma move_zero (hr : Ready r z) (F : Frame (normalBundle n z)) (w : S m) :
    move r z (F.M (r 0)) 0 w = F.point := by
  induction z using Quot.ind with
  | mk v =>
    obtain ⟨k,t,a⟩ := v
    choose p hp using (ready_cell r t a).mp hr
    refine (move_cell a _ 0 w hp).trans ((blend_left _ _ _ _ _).trans ?_)
    apply FramedString.point_eq_frame
    intro s i hi
    have gs := at_live hi (bar (Axes n)) (normalSimplex (Model n) k a)
    have gr := at_live (hp 0) (bar (Axes n)) (normalSimplex (Model n) k a)
    exact ((F.agrees gr gs).symm.trans (congrArg (· * F.M (r 0))
      (edge_cell (normalSimplex (Model n) k a) (hp 0) hi)))

lemma move_one (hr : Ready r z) (g : Axes n) (w : S m) (d : FramedString n m)
    (hv : ∀ i, obj (Model n) (r i) z = d.str.val.1 i)
    (ha : ∀ i j, arrow (Model n) (r i) (r j) z = d.str.val.2 i j)
    (hm : ∀ i, derivative (arrow (Model n) (r 0) (r i) z) * g = d.M i) :
    move r z g 1 w = d.point w := by
  induction z using Quot.ind with
  | mk v =>
    obtain ⟨k,t,a⟩ := v
    choose p hp using (ready_cell r t a).mp hr
    refine (move_cell a g 1 w hp).trans ((blend_right _ _ _ _ _).trans ?_)
    apply FramedString.point_congr
    · exact fun i _ => (obj_cell a (hp i)).symm.trans (hv i)
    · exact fun i j _ _ => (arrow_cell a (hp i) (hp j)).symm.trans (ha i j)
    · exact fun i _ => (congrArg (fun b => derivative b * g)
        (arrow_cell a (hp 0) (hp i)).symm).trans (hm i)

end FiniteOrderTools.FiniteGerms.ReadCut
