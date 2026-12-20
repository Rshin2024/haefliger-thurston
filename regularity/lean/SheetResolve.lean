import SheetStep

/-! Bounded lifting through all exterior-sheet kernels simultaneously.
At sheet length p+1 the error in total degree p vanishes. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} 

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Paths Wall Finsupp
variable {I : Type} {q : I → ℕ}
    {X₀ : Matrix (Diagram.shape (Graph.act ι)) q}
    {R : DiagramFilling (acting ι) p}

variable {C : Localize.Control D R} {v : Cut.Col ι R.Index (Bundle ι)}
    {s a b u w : ℕ}

variable {f₀ : ℕ → ℕ}

variable {y₀ z₀ : ℕ → Cut.Col ι R.Index (Bundle ι)}

variable [DecidableEq ι] [Nonempty ι]

def iterPrice (ι : Type) [Fintype ι] (p k : ℕ) (P f : ℕ→ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | s+1 => payment ι p (k+2*s) P (iterPrice ι p k P f s)

def finalPrice (ι : Type) [Fintype ι] (p k b : ℕ) (P f : ℕ → ℕ) :=
  iterPrice ι p (k+2) P (fee p k b f P) (p+1)

def finishAt (p k : ℕ) := k+2+2*(p+1)

theorem Induction.reach (h : Induction C 0 k f₀ y₀ z₀) (s : ℕ) (e : k+2*s ≤ t) :
    ∃ u v, Induction C s (k+2*s) (iterPrice ι p k C.price f₀ s) u v := by
  induction s with
  | zero =>
    rw [mul_zero,add_zero,iterPrice]
    exact ⟨_,_,h⟩
  | succ s ih =>
    obtain ⟨u,v,a⟩ := ih (by omega)
    rw [iterPrice,show k+2*(s+1)=k+2*s+2 by omega]
    exact ⟨_,_,a.step (by omega)⟩

structure Result (C : Localize.Control D R) (k : ℕ) (f : ℕ → ℕ)
    (y : ℕ → Cut.Col ι R.Index (Bundle ι)) : Prop where
  filling : Filling (Cut.level R.stage) ((W ι).totalGrade (Cut.degree R.h) (p+1))
    (Cut.run (W ι) R.X ι) y (destination R)
  terms : ∀ n, Terms (term C 0 k (n+2*k) (p+1)) (f n) (y n)
  valid : ∀ n, y n ∈ marked ι R.Index

theorem resolve (h : C.Pass k b f₀) (a : Terms (Tower.Light.occupant D) b R.value)
    (e : 0<p) (r : finishAt p k ≤ t) :
    ∃ u, Result C (finishAt p k) (finalPrice ι p k b C.price f₀) u := by
  unfold finishAt at r
  have v := initiate h (by omega) a e
  obtain ⟨u,w,b⟩ := v.reach (p+1) r
  exact ⟨u,b.trial.finish (fun _ => ends (b.z _) (Nat.lt_succ_self _))
    (fun _ => degree (b.y _)),b.y,b.cy⟩

end HaefligerThurston.Sheets
