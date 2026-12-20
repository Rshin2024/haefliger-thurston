import SheetStartCost

/-! Invariant of the induction on the number of sheet coordinates.
The error has length at least s, and projects to zero in the time window. -/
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

open Paths Wall Finsupp
variable {I : Type} {q : I → ℕ}
    {X₀ : Matrix (Diagram.shape (Graph.act ι)) q}
    {R : DiagramFilling (acting ι) p}

variable {C : Localize.Control D R} {v : Cut.Col ι R.Index (Bundle ι)}
    {s a b u w : ℕ}

variable {f₀ : ℕ → ℕ}

variable {y₀ z₀ : ℕ → Cut.Col ι R.Index (Bundle ι)}

structure Induction (C : Localize.Control D R) (s k : ℕ) (f : ℕ → ℕ)
    (v e : ℕ → Cut.Col ι R.Index (Bundle ι)) : Prop where
  trial : Trial (W ι) R.X R.stage (destination R) v e
  y : ∀ n, Terms (term C 0 k (n+2*k) (p+1)) (f n) (v n)
  z : ∀ n, Terms (term C s k (n+2*k) p) (f n) (e n)
  cy : ∀ n, v n ∈ marked ι R.Index
  cz : ∀ n, e n ∈ marked ι R.Index
  errors : ∀ n i, Cut.level R.stage i < n → origin ι (e n i) = 0

def fee (p k b : ℕ) (f P : ℕ→ℕ) (n : ℕ) :=
  starter p (f (n+1)) + price0 p k b f P n

variable [DecidableEq ι]

theorem initiate (h : C.Pass k b f₀) (r : k+2 ≤ t) (a : Terms (Tower.Light.occupant D) b R.value)
    (e : 0<p) :
    Induction C 0 (k+2) (fee p k b f₀ C.price)
      (initial ι (stage C k)) (defect (W ι) R.X ι (stage C k) (target R)) where
  trial := start C _
  y n := (widen (initial_cost h (by omega) n) le_rfl (by omega : k+1≤k+2)
    (by omega : n+1+2*k≤n+2*(k+2))).enlarge (Nat.le_add_right ..)
  z n := (widen (defect_cost h r a e n) le_rfl le_rfl
    (by omega : n+1+2*k+1≤n+2*(k+2))).enlarge (Nat.le_add_left ..)
  cy := start_marked h
  cz := error_marked h a e
  errors := origin_defect h

end HaefligerThurston.Sheets
