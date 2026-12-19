import ColorCompare

/-! All surface entries have a common exterior, and a distinguished
edge has the identity there, including the normalization at the first vertex. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}
open Color.Source
variable {M : Type} [AddCommGroup M] {w : RawEdge ι}
variable (a : Ready ε d A) (u : Edge.Margin ε E V) (q : Color.Good E d A f)
include a u q

lemma compact : Tower.Light.Resident V d (smallCost A) 1 (small E d A f) := by
  have h := has_reference (E:=E) (d:=d) (A:=A) (f:=get f ∅) (q.small ∅)
  exact (compare a u (q.small ∅) h.1 h.2).2.2

lemma individual (i : Set ι) :
    Graph.Smooth d (triangleCost A) (normalizeAt (surface E d A f i)) ∧
      Same V (surface E d A f i) (plots f ∅ ∘ bary Edge.leftAxis) := by
  by_cases e : i=∅
  · subst i
    have h := has_reference (E:=E) (d:=d) (A:=A) (f:=get f ∅) (q.small ∅)
    obtain ⟨x,b,_⟩ := compare a u (q.small ∅) h.1 h.2
    rw [surface,other,ite_eq_left rfl]
    exact ⟨x,b.trans (lower_common ((Same.symm h.2).restrict (u.includes a.pos.le)))⟩
  · obtain ⟨x,b,_⟩ := compare a u (q.small i) (q.small i) (q.same i i)
    rw [surface,other,ite_eq_right e]
    exact ⟨x,b.trans (lower_common ((q.same i ∅).restrict (u.includes a.pos.le)))⟩

lemma common_exterior :
    Color.Good V d (triangleCost A) (palette (surface E d A f)) := by
  constructor
  · intro i
    rw [actual]
    exact (individual a u q i).1
  · intro i j
    rw [actual,actual]
    exact (individual a u q i).2.trans (individual a u q j).2.symm

omit q in
lemma listed (b : Terms (member E d A 1) r w) :
    Terms (Single V d (triangleCost A) 2) r (read (cell E d A) w) ∧
    Terms (Tower.Light.Resident V d (smallCost A) 1) r (read (small E d A) w) := by
  constructor
  · apply b.change
    rintro _ ⟨f,h,_,rfl⟩
    exact ⟨_,common_exterior a u h,read_one ..⟩
  · apply b.change
    rintro _ ⟨f,h,_,rfl⟩
    rw [read_one]
    exact compact a u h

end HaefligerThurston.Sheets.Triangle
