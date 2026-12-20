import SheetBudget

/-! Lifting a compact marked difference to a tuple of colors. The
distinguished coordinate is unchanged; all others use the same
reference in the two summands. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

variable {u : Graph.Chains ι}

def paint (f : Letter ι n) : Paint ι n := combine (fun _ => f)

lemma repeated (f : Letter ι n) :
    diagonal ι (Set ι) (Diagram.trace (actual f) (simplex (Graph.whole n))) =
      realize (paint f) := by
  rw [diagonal,Diagram.Morph.pass_trace]
  rfl

lemma paint_marked (a : Graph.Marked E d A n u) :
    Color.Marked E E d A n (diagonal ι (Set ι) u) := by
  obtain ⟨F,H,g,rfl⟩ := a
  refine ⟨paint F,paint H,⟨⟨fun _ => g.left,fun _ _ => Same.refl _ _⟩,
    ⟨fun _ => g.right,fun _ _ => Same.refl _ _⟩,fun _ => g.same⟩,?_⟩
  change diagonal _ _ (Diagram.trace (actual F) _ - Diagram.trace (actual H) _) = _
  rw [map_sub,repeated,repeated,difference_eq]

lemma paint_terms (a : Graph.Marked E d A n u) :
    Terms (Single E d A n) 2 (diagonal ι (Set ι) u) := by
  obtain ⟨F,H,g,h⟩ := paint_marked a
  rw [h,difference_eq]
  exact (Terms.single ⟨F,g.left,rfl⟩).sub (Terms.single ⟨H,g.right,rfl⟩)

lemma all_hit (s : Other ι) : hit (Localize.coordinates ι) (outside ι s) := by
  obtain ⟨i,e⟩ := Set.nonempty_iff_ne_empty.mpr s.property
  exact ⟨i,by simp [Localize.coordinates],e⟩

lemma no_outside {h' : Paint ι n} {l : List ι} (h : ∀ i,i∈l)
    (e : equalOn E (get f ∅) (get h' ∅)) :
    forget ι (realize (replace E d A (hit l) ∅ f)) =
      forget ι (realize (replace E d A (hit l) ∅ h')) := by
  rw [forget,restrict_realize,restrict_realize]
  apply congrArg realize
  apply ext
  intro S
  change get (replace E d A (hit l) ∅ f) (outside ι S) =
    get (replace E d A (hit l) ∅ h') (outside ι S)
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr S.property
  have a : hit l (outside ι S) := ⟨i,h i,hi⟩
  rw [replaced,replaced,ite_eq_left a,ite_eq_left a,reference_eq e]

end HaefligerThurston.Sheets
