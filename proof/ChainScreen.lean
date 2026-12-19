import ChainGrowth
import FourierLightOriginal

/-! The fully cut matrix with its prescribed initial value and all
three occurrence budgets. Every coordinate has its selected wall. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

def actions (ι : Type) [Fintype ι] (p : ℕ) := Fintype.card ι * Cut.steps p

def coordinates (ι : Type) [Fintype ι] : List ι := (Finset.univ : Finset ι).toList

lemma length_coordinates (ι : Type) [Fintype ι] :
    (coordinates ι).length = Fintype.card ι := by simp [coordinates]

structure Screen (D : Gate ι p t) (x : Normal (Actual ι)) (m : ℕ) (f g : ℕ → ℕ) where
  matrix : DiagramFilling (acting ι) p
  data : Control D matrix
  test : data.Pass (actions ι p) m g
  rows : data.price = f
  covers : data.covers Set.univ
  first : matrix.value = Diagram.orbit _ ((Diagram.Torus.style ι).lift x)

def checks (τ : Trace Q J) (ν : J) (D : Gate ι Q.d t) (x : Normal (Actual ι)) (m : ℕ) :=
  Screen D x m (rowCost Q.d (totalPrice τ ν) (Fintype.card ι))
    (width Q.d m (totalPrice τ ν) (Fintype.card ι))

def Certificate.all (c : Certificate τ ν D) {x : Normal (Actual ι)}
    (e : Diagram.BoundsInLimit (τ.path ν) x) (h : Light.Input D m x)
    (u : actions ι Q.d ≤ t) : checks τ ν D x m := by
  let C := c.control e
  let q := coordinates ι
  have l : q.length = Fintype.card ι := length_coordinates _
  have z : q.length * Cut.steps Q.d ≤ t := by rw [l]; exact u
  have g : C.Pass 0 m C.price := c.start e m h
  refine ⟨_,C.series q,?_,?_,?_,Control.keeps q⟩
  · have y := g.iterate q z
    rw [Control.sum_price,l] at y
    exact y
  · rw [Control.series_price,l]
    rfl
  · have a := C.covers_series q
    have b : {i | i∈q} = Set.univ := by ext;simp [q,coordinates]
    rwa [b] at a

end HaefligerThurston.Localize
