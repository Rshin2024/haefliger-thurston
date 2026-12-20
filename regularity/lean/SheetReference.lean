import FourierGraphColorRules

/-! Choose one smooth reference for each exterior equivalence class.
The choice is made afresh at each degree and analytic bound. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}

abbrev Letter (ι : Type) [Fintype ι] (n : ℕ) := Model ι (Fin (n+1))
abbrev Bundle (ι : Type) [Fintype ι] := Cycle ι (Set ι)
abbrev Paint (ι : Type) [Fintype ι] (n : ℕ) := Palette ι (Set ι) (Fin (n+1))

def fit (d : ℝ) (A : ℕ→ℝ) (f : Letter ι n) := Smooth d A (normalizeAt (sample f id))
def equalOn (E : Set (Graph.Ω ι)) (f g : Letter ι n) := Same E (sample f id) (sample g id)

def candidates (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Letter ι n) :=
  {g : Letter ι n | fit d A g ∧ equalOn E f g}

def chooseOne (S : Set (Letter ι n)) : Letter ι n :=
  if h : S.Nonempty then h.choose else Diagram.Family.point _ _ 1

def reference (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (f : Letter ι n) :=
  chooseOne (candidates E d A f)

lemma reference_eq {f g : Letter ι n} (e : equalOn E f g) :
    reference E d A f = reference E d A g := by
  apply congrArg chooseOne
  ext v
  exact ⟨fun h => ⟨h.1,Same.trans (Same.symm e) h.2⟩,
    fun h => ⟨h.1,Same.trans e h.2⟩⟩

lemma has_reference {f : Letter ι n} (e : fit d A f) :
    fit d A (reference E d A f) ∧ equalOn E f (reference E d A f) := by
  have a : (candidates E d A f).Nonempty := ⟨f,e,Same.refl _ _⟩
  rw [reference,chooseOne,dite_eq_left a]
  exact a.choose_spec

def combine (f : κ → Letter ι n) : Palette ι κ (Fin (n+1)) where
  vertex j i := (f i).vertex j
  value x i := (f i).value x
  valid a := funext fun i => (f i).valid a

lemma combine_get (F : Palette ι κ (Fin (n+1))) :
    combine (get F) = F := rfl

lemma get_combine (f : κ → Letter ι n) (i : κ) :
    get (combine f) i = f i := rfl

lemma ext {F H : Palette ι κ (Fin (n+1))} (h : ∀ i, get F i = get H i) : F=H :=
  congrArg combine (funext h)

end HaefligerThurston.Sheets
