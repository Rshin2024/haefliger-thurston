import FourierVerticalAction
/-!
# Transport of each selected-sheet equation on complete entries
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {F G : Map ι I n} {W : Witness a}

open FiniteSlot
variable [DecidableEq ι] [Nonempty ι] {x y : X.Entry a n}

lemma buffered (j : X.selectedAxis)
    (k : ∀ i, Look (buffer X j.val X.gap) (x.slot i) (y.slot i)) :
    ((X.full a).tests.sheet j).same x y := by
  constructor
  · have b : represent x.germ x.slot := x.rep
    have c : represent y.germ y.slot := y.rep
    apply (X.cells.whole_sheet (room_bound I X.tag) (L:=defaultWidth I X.tag)
      (x:=x.germ) (y:=y.germ) (fun _ _ => le_rfl) (X.point j) b c).mpr
    filter_upwards [(Actor.source x).small X.gap_pos] with i e
    intro t z hz
    let p := (frame X.tag).symm z
    have u : p∈stripAt X.anchor j.val := coord_strip X.tag (j:=X.point j) hz
    have f (s) : (x.slot i).val s p∈buffer X j.val X.gap := by
      have g : |(x.slot i).val s p j.val-p j.val|≤X.gap := by
        rw [←Real.norm_eq_abs]
        exact (PiLp.norm_apply_le ((x.slot i).val s p-p) _).trans (e s p)
      constructor <;> linarith [abs_le.mp g,u.1,u.2]
    exact congrArg (frame X.tag)
      (trajectory_zero (u:=x.slot i) (v:=y.slot i) p (fun s => k _ _ (f s)) t).symm
  intro i
  change Look (stripAt X.anchor j.val) (x.slot i) (y.slot i)
  apply (k i).mono
  intro z h
  change z∈stripAt X.anchor j.val at h
  constructor <;> linarith [h.1,h.2,X.gap_pos]

namespace Actor
variable (u : Actor a X Y r)

theorem selected (j : Y.selectedAxis)
    (h : ((X.full a).tests.sheet (u.link.flag j)).same x y)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    ((Y.full a).tests.sheet j).same (u.act x v w) (u.act y v w) :=
  buffered j (fun i => u.execute_observed i (x.allowed i) (y.allowed i)
    (Y.selected j.property) (h.2 i) v w)

end Actor

end HaefligerThurston.Fourier.Vertical
