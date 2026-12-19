import ColorBoundary

/-! Factor a normalized sheet tuple with only the distinguished
entry altered. The new compact edge is placed in that entry alone. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}

def current (f : Paint ι 1) (i : Set ι) := normalizeAt (plots f i)
def background (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Paint ι 1) :=
  normalizeAt (sample (reference E d A (get f ∅)) id)

def other (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Paint ι 1) (i : Set ι) :=
  if i=∅ then background E d A f else current f i

def localEdge (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Paint ι 1) (t : Point 1) :=
  current f ∅ t * (background E d A f t)⁻¹

def surface (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Paint ι 1) :=
  fun i => blend (current f i) (other E d A f i)

def cell (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Paint ι 1) :=
  item (surface E d A f)

def old (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Paint ι 1) :=
  item (other E d A f)

def small (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Paint ι 1) :=
  Edge.item (localEdge E d A f)

lemma initial (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Paint ι 1) (i : Set ι) :
    current f i (corner 0) = 1 ∧ other E d A f i (corner 0) = 1 := by
  rw [other]
  split <;> exact ⟨mul_inv_cancel _,mul_inv_cancel _⟩

lemma local_other (f : Paint ι 1) :
    (fun i t => current f i t * (other E d A f i t)⁻¹) = line (localEdge E d A f) := by
  funext i t
  by_cases a : i=∅
  · rw [a,line,ite_eq_left rfl,other,ite_eq_left rfl];rfl
  rw [line,ite_eq_right a,other,ite_eq_right a,mul_inv_cancel]

theorem formula (f : Paint ι 1) :
    Diagram.face _ (cell E d A f) = focus ι (small E d A f) - realize f + old E d A f := by
  unfold cell surface
  rw [boundary _ _ (fun i => (initial E d A f i).1.trans (initial E d A f i).2.symm),
    local_other,line_focus,show current f = (fun i => normalizeAt (plots f i)) from rfl,normalize,recover]
  rfl

end HaefligerThurston.Sheets.Triangle
