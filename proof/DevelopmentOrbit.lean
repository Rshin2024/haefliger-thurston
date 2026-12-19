import DevelopmentJoined

/-! Transport of the whole integral action to the ambient orbit complex. -/
noncomputable section
namespace HaefligerThurston.Development.Finite
open Smooth Fourier Fourier.Vertical AffinePlot
open Refinement Refinement.Tuples
open scoped Classical Diagram
open Placement.Linear.Model
variable {ι I J : Type} [Fintype ι] {n m r : ℕ}
    {X Y : Stage ι I} {Z : Stage ι J}
    {a : ThinArray.Weight I} {x : FinPlot ι n}
    {α β : ι → ℝ} (L : Space ι ≃L[ℝ] Space ι)

variable {L} {R : Space ι ≃L[ℝ] Space ι} {u : Actor a X Y r} {i : I}
  {g : Point r → Equiv.Perm (Space ι)}
open Diagram (trace)

variable [Nonempty ι]

lemma Frames.words (h : Frames u i L R g) (k : Next Y Z) (e : Fits X x)
    (v : Raw (Shift.Grid r n)) :
    record R Y.anchor Z.anchor (Shift.terms u i e v) =
    trace ((form g).join (form (label L X.anchor Z.anchor x).val)) (q _ v) := by
  apply Placement.Linear.by_words
    (f:=(record R Y.anchor Z.anchor).comp (Shift.terms u i e))
    (g:=(trace ((form g).join (form (label L X.anchor Z.anchor x).val))).comp (q _))
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Shift.terms,Placement.Linear.draw_empty,
      map_zero]
    exact (map_zero _).symm.trans (congrArg _ (simplex_nil (X:=Shift.Grid r n)).symm)
  intro m v
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Shift.terms,Placement.Linear.draw_vector]
  rw [forget R k (allowed (x:=Shift.cell u i e v) (u.fits i e _ _))]
  exact h.vector k e v

def symbol (g : Point r → Equiv.Perm (Space ι)) : Raised ι :=
  Diagram.draw (form g) (simplex (Graph.whole r))

lemma Frames.action (h : Frames u i L R g) (k : Next Y Z)
    {z : (space ι).A} (e : z ∈ admissible X) :
    record R Y.anchor Z.anchor (Shift.fire u i z) =
      (Diagram.vertical (principal ι)).act (symbol g) (record L X.anchor Z.anchor z) := by
  apply eq_of_span (f:=(record R Y.anchor Z.anchor).comp (Shift.fire u i))
    (g:=((Diagram.vertical (principal ι)).act (symbol g)).comp (record L X.anchor Z.anchor)) _ e
  rintro _ ⟨n,x,hx,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Shift.fire_gen u i hx,record_gen,
    encode_gen,h.words k hx,symbol,Diagram.vertical,Diagram.Morph.act_trace,pair_simplex]
  rfl

end HaefligerThurston.Development.Finite
