import FourierVerticalRetained
/-!
# Reading a joined palette in the normalized coefficient complex from its restricted values
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

namespace OnPaint
open Graph Graph.Color
open scoped Diagram
variable {M : Graph.Model ι (Fin (r+1))} {P : Sheets.Paint ι n}
    {g : Point r→Lifts ι} {α : ι→ℝ} {L R : Space ι≃L[ℝ]Space ι}
    {E : Set (Graph.Ω ι)} {U : Point n→Equiv.Perm (Space ι)}

open Slot.Develop
open Placement.Linear.Model (gen simplex_vector simplex_id)
open FreeAbelianGroup

lemma descends (x : FinPlot ι n)
    (u : ∀ k, ∀ v : Fin (k+1)→Fin (n+1), Slot.Develop.decode α L (P.pull v)=x.pull (corner ∘ v))
    (q : Raw (Fin (n+1))) :
    Slot.Develop.raw α L (Source.view P q) =
      Placement.Linear.Model.simplex (M:=localModel ι) x q := by
  apply Placement.Linear.by_words (f:=(Slot.Develop.raw α L).comp (Source.view P))
  · rw [AddMonoidHom.comp_apply,Source.view_word,show Source.atom (Diagram.label P []) = 0 from rfl,map_zero,
      Placement.Linear.Model.simplex,Placement.Linear.draw_empty]
  intro k v
  rw [AddMonoidHom.comp_apply,Source.view_word,Diagram.vector,Source.atom,raw_of,Source.center,
    Slot.Develop.move,u,simplex_vector]

theorem read (x : FinPlot ι n)
    (u : ∀ k, ∀ v : Fin (k+1)→Fin (n+1), Slot.Develop.decode α L (P.pull v)=x.pull (corner ∘ v)) :
    Slot.Develop.read α L (Color.realize P) =
      _root_.HaefligerThurston.Vertical.project (localModel ι) (gen (M:=localModel ι) x) := by
  rw [Slot.Develop.read,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Color.realize,
    Source.unpack_trace,descends _ u,simplex,Diagram.Grid.raw_q,map_sub,
    Diagram.Grid.removes_empty (Placement.Linear.Model.simplex (M:=localModel ι) x)
      (Placement.Linear.draw_empty _),sub_zero]
  have e : Diagram.Grid.normalize _ (word (Graph.whole n)) =
      _root_.HaefligerThurston.Vertical.projection _ (Stairs.ordered n) := rfl
  rw [e,← _root_.HaefligerThurston.Vertical.project_simplex,simplex_id,
    _root_.HaefligerThurston.Vertical.idem]

end OnPaint

open Graph Graph.Color
open scoped Diagram
namespace View
variable [DecidableEq ι] [Nonempty ι] {N : ℕ}
    {X Y : Stage ι I} {K : I→Slot.Chart ι N b} (H : View X K)
    {W : Witness a} {C : Paths.Spectral.Compression W K}
    {D : I→ℝ} {P : I→Sheets.Paint ι n} (x : Paths.Spectral.Reading C D A P)
    (u : Actor a X Y r) (i : I)
    {M : Graph.Model ι (Fin (r+1))} {g : Point r→Lifts ι} {R : Space ι≃L[ℝ]Space ι}

theorem read (s : Fin (m+1)→(Fin (r+1)×Fin (n+1)))
    (hh : ∀ t, (torus ι).ρ (g t)=Graph.sample M id t)
    (l : ∀ t, torusGauge (g t) 1≤Graph.band N/8)
    (f : ∀ t z, u.g i t z=R (action (g t) ((C.map i).symm z))) :
    Slot.Develop.read Y.anchor R (Color.realize ((Color.join M (P i)).pull s)) =
      _root_.HaefligerThurston.Vertical.project (FiniteSlot.model (Space ι))
        (Placement.Linear.Model.gen (M:=FiniteSlot.model (Space ι))
          (u.execute i ((H.entry x).allowed i) (corner ∘ (Prod.fst ∘ s)) (corner ∘ (Prod.snd ∘ s)))) := by
  apply OnPaint.read
  intro k v
  rw [Diagram.Family.pull_pull,H.execute x u i _ hh l f]
  have z := u.execute_pull i ((H.entry x).allowed i) (corner ∘ (Prod.fst ∘ s))
    (corner ∘ (Prod.snd ∘ s)) (corner ∘ v)
  simp only [Function.comp_apply,bary_corner] at z
  exact z.symm

end View

end HaefligerThurston.Fourier.Vertical
