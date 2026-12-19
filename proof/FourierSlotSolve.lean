import FourierSlotKernels
/-!
# One additive solution for all given spectator equations on mixed tail columns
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
    {H' : O→AddSubgroup (FreeAbelianGroup W)}

lemma lower (e : T.Within X) (s : T.Inside S) (hp : 0<p)
    (h : T.Resolves p) (hn : n<p) : (all T X S).Fills n := by
  intro W _ H'
  apply (((all T X S).domain H').C.vanishes _).mpr
  intro z hz
  obtain ⟨u,v⟩ := fit_iff.mp hz.1
  have z' : X.model.d.comp z=0 := hz.2
  have eq (i : FreeAbelianGroup W) : X.model.d (z i)=0 :=
    DFunLike.congr_fun z' i
  obtain ⟨b,l⟩ := common (T:=T) (X:=X) (z:=z) (fun i => compact_iff.mpr (u i))
  obtain ⟨f,r⟩ := (T.patch b).solves X (e b) (s b) hp (h b).lower hn
  have k (i) := r.1 (z i) ⟨l i,eq i⟩
  refine ⟨f.comp z,fit_iff.mpr ⟨fun i => ⟨b,(k i).1⟩,fun j i a => r.2 j _ (v j i a)⟩,?_⟩
  exact AddMonoidHom.ext (fun i => (k i).2)

lemma on_all [Finite W] (h : ∀j,H' j=⊤)
    (v : Subsingleton ((T.selected X S).union.C.H n)) :
    Subsingleton (((all T X S).domain H').C.H n) := by
  apply (((all T X S).domain H').C.vanishes _).mpr
  intro z hz
  have k := (selected_iff h).mp hz.1
  have z' : X.model.d.comp z=0 := hz.2
  have body (i : W) := (T.selected X S).union.C.fill n v (k (FreeAbelianGroup.of i))
    (show X.model.d (z (FreeAbelianGroup.of i))=0 from DFunLike.congr_fun z' _)
  choose f hf r using body
  refine ⟨FreeAbelianGroup.lift f,(selected_iff h).mpr ?_,?_⟩
  · exact FiniteSlot.on_columns (M:=X.model) (fun i => by
      rw [FreeAbelianGroup.lift_apply_of];exact hf i)
  change X.model.d.comp (FreeAbelianGroup.lift f)=z
  apply FreeAbelianGroup.lift_ext
  intro i
  rw [AddMonoidHom.comp_apply,FreeAbelianGroup.lift_apply_of]
  exact r i

end Rect

end HaefligerThurston.Fourier.Slot
