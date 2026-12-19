import FourierVerticalTrack
/-!
# Conjugation on compact representatives in one connected source cell
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}

open Graph

lemma base_align (x y : Space ι) :
    Align (FiniteSlot.Plot.base : FinPlot ι n).val FiniteSlot.Plot.base.val x y := by
  apply align_deltas
  intro t
  filter_upwards with q
  simp only [beat,show travel (FiniteSlot.Plot.base : FinPlot ι n).val = fun _ _ z => z from rfl,
    sub_self]

namespace Develop
variable {c : Key X.tag}

lemma cell_align (e : Develop X Y f g) (h : Link X Y) (k : Fits X f)
    (u : Inner (X.room.cell c) f) (z : Space ι) :
    Align f.val g.val z (z+h.translation c) := by
  have a := (e.aligned h k (z+h.translation c)).symm
  by_cases v : z∈X.room.cell c
  · rw [←h.translation_eq v,Sheet.composite,Sheet.identity] at a
    rwa [←h.translation_eq v]
  let y := Sheet.change Y.anchor X.anchor (z+h.translation c)
  have b : y∉X.room.cell c := by
    intro p
    have d := h.translation_eq p
    rw [show Sheet.change X.anchor Y.anchor y=z+h.translation c by
      unfold y;rw [Sheet.composite,Sheet.identity]] at d
    exact v ((add_right_cancel d).symm ▸ p)
  exact (u.exterior z v).trans ((base_align z y).trans ((u.exterior y b).symm.trans a))

lemma cell_action (e : Develop X Y f g) (h : Link X Y) (k : Fits X f)
    (u : Inner (X.room.cell c) f) (t : Point n) (z : Space ι) :
    g.val t (z+h.translation c)=f.val t z+h.translation c :=
  trajectory z _ (fun _ => e.cell_align h k u _) t

end Develop

namespace Actor
variable (u : Actor a X Y 0) [Nonempty ι]

lemma execute_cell (i : I) {c : Key X.tag} (hf : Fits X f)
    (u' : Inner (X.room.cell c) f) (t : Point n) (z : Space ι) :
    (u.execute i hf (fun _ => AffinePlot.last 0) corner).val t
      (u.g i (AffinePlot.last 0) (z+u.link.translation c)) =
    u.g i (AffinePlot.last 0) (f.val t z+u.link.translation c) := by
  let g := changePlot u.link (hf.pull (corner : Fin (n+1)→Point n))
  have a : Develop X Y f g := by
    have w : Develop X Y (f.pull corner) g := developed u.link (hf.pull corner)
    rwa [FiniteSlot.Plot.pull_id] at w
  have h := a.cell_action u.link hf u' t z
  rw [execute,apply_value,only_point (bary _ t)]
  change u.g i (AffinePlot.last 0) (g.val t ((u.g i (AffinePlot.last 0)).symm
    (u.g i (AffinePlot.last 0) (z+u.link.translation c))))=_
  rw [Equiv.symm_apply_apply,h]

end Actor

end HaefligerThurston.Fourier.Vertical
