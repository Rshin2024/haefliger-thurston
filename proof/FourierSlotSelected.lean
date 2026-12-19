import FourierSlotOperator
/-!
# One fully observed sheet suffices at the top degree in the presence of arbitrary spectators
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


variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {w : Weight I} {X : Medium w F} {G : Type} [Group G]
    {x y : X.Plot n} {φ : X.val→*G}


variable [FiniteDimensional ℝ F] {T : Layers w F H} {S : O→I→Set F}

lemma one_test [Finite W] (e : T.Within X) (s : T.Inside S) (hp : 0<p)
    (h : T.Resolves p) (V : O→AddSubgroup (FreeAbelianGroup W)) (k : O) (v : V k=⊤) :
    Subsingleton (((all T X S).domain V).C.H p) := by
  apply (((all T X S).domain V).C.vanishes _).mpr
  intro z hz
  obtain ⟨u,a⟩ := fit_iff.mp hz.1
  have z' : X.model.d.comp z=0 := hz.2
  have eq (i : FreeAbelianGroup W) : X.model.d (z i)=0 :=
    DFunLike.congr_fun z' i
  obtain ⟨b,l⟩ := common (T:=T) (X:=X) (z:=z) (fun i => compact_iff.mpr (u i))
  obtain ⟨f,r,t⟩ := Natural.smooth (T.patch b) (e b) (s b) hp (h b).lower k
  have j (i) := r (z i) ⟨l i,eq i⟩ (a k i (by rw [v];trivial))
  refine ⟨f.comp z,fit_iff.mpr ⟨fun i => ⟨b,(j i).1⟩,fun l i w => t l _ (a l i w)⟩,?_⟩
  exact AddMonoidHom.ext (fun i => (j i).2)

theorem selected_one [Finite W] (h : R.Bounded) (hL : ∀ i l, 1≤L i l) (hp : 0<p)
    (low : Family.Low I Q p) (H' : O→AddSubgroup (FreeAbelianGroup W)) (k : O)
    (htop : H' k=⊤) :
    Subsingleton (((equations R B j a L f).domain H').C.H p) :=
  one_test (T:=R.layers B j a) (X:=R.model a D P L) (R.within B j a L)
    (R.inside B j (R.contained h D P hL f) a)
    hp (R.resolve B j a hp low) H' k htop

end Rect

end HaefligerThurston.Fourier.Slot
