import FourierSlotSolve
/-!
# The exact tail equations for the finite-exception comparison, including all selected sheets
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

namespace Rect
open ThinArray ThinArray.Slit
open Placement.Linear (Model)
open ThinArray.Sheet (E slab)

variable {I D J P K Q H O W : Type} [Fintype J] [DecidableEq J] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {n p : ℕ} (R : Cells I K J)
  (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H)
  (a : Weight I) (L : I→J→ℝ) (f : O→J)


theorem fills (h : R.Bounded) (hL : ∀ i l, 1≤L i l) (hp : 0<p)
    (low : Family.Low I Q p) (hn : n<p) :
    (equations R B j a L f).Fills n :=
  lower (T:=R.layers B j a) (X:=R.model a D P L) (R.within B j a L)
    (R.inside B j (R.contained h D P hL f) a)
    hp (R.resolve B j a hp low) hn

theorem selected_le [Finite W] (h : R.Bounded) (hL : ∀ i l, 1≤L i l) (hp : 0<p)
    (low : Family.Low I Q p) (H' : O→AddSubgroup (FreeAbelianGroup W)) (k : O)
    (htop : ∀ j,H' j=⊤) (hn : n≤p) :
    Subsingleton (((equations R B j a L f).domain H').C.H n) :=
  on_all (T:=R.layers B j a) (S:=fun l i => slab D P (f l) (L i (f l)))
    (X:=R.model a D P L) htop (R.smooth_selected B j h hL a f k hp low hn)

theorem selected [Finite W] (h : R.Bounded) (hL : ∀ i l, 1≤L i l) (hp : 0<p)
    (low : Family.Low I Q p) (H' : O→AddSubgroup (FreeAbelianGroup W)) (k : O)
    (htop : ∀ j,H' j=⊤) :
    Subsingleton (((equations R B j a L f).domain H').C.H p) :=
  selected_le R B j a L f h hL hp low H' k htop le_rfl

omit [FiniteDimensional ℝ Q] in
theorem compact_ker {z : (R.model a D P L).model.A} :
    z∈(equations R B j a L f).compact.ker n ↔
      z∈(R.compactTest B j a L).fit n :=
  compact_iff (T:=R.layers B j a) (X:=R.model a D P L)

omit [FiniteDimensional ℝ Q] in
theorem sheet_ker (k : O) {z : (R.model a D P L).model.A} :
    z∈((equations R B j a L f).sheet k).ker n ↔
      z∈(R.model a D P L).model.grade n ∧
      (sheetMap (R.model a D P L) (fun i => slab D P (f k) (L i (f k)))).linear z=0 :=
  sheet_iff (S:=fun i => slab D P (f k) (L i (f k))) (X:=R.model a D P L)

end Rect

end HaefligerThurston.Fourier.Slot
