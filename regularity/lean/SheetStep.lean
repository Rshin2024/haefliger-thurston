import SheetInduction

/-! The quantitative induction step with one extra sheet index. -/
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
variable {y : Bundle ι} {f : Paint ι n}

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Paths Wall Finsupp
variable {I : Type} {q : I → ℕ}
    {X₀ : Matrix (Diagram.shape (Graph.act ι)) q}
    {R : DiagramFilling (acting ι) p}

variable {C : Localize.Control D R} {v : Cut.Col ι R.Index (Bundle ι)}
    {s a b u w : ℕ}

variable {f₀ : ℕ → ℕ}

variable {y₀ z₀ : ℕ → Cut.Col ι R.Index (Bundle ι)}

def payment (ι : Type) [Fintype ι] (p k : ℕ) (P f : ℕ→ℕ) (n : ℕ) :=
  let w := f (n+1) * coneCost ι p
  f (n+1) + w + w * vPrice p (P (n+1+2*k))

namespace Induction
variable (h : Induction C s k f₀ y₀ z₀) (r : k+2≤t)

include h r

lemma increased (n : ℕ) :
    Terms (term C (s+1) (k+1) (n+1+2*k) (p+1)) (f₀ (n+1) * coneCost ι p)
      ((transfer C k).increment z₀ n) := raise (h.z (n+1)) (by omega) (by omega)

lemma y_next (n : ℕ) :
    Terms (term C 0 (k+2) (n+2*(k+2)) (p+1)) (payment ι p k C.price f₀ n)
      ((transfer C k).correct y₀ z₀ n) := by
  apply Terms.enlarge _ (Nat.le_add_right ..)
  exact (widen (h.y (n+1)) le_rfl (by omega) (by omega)).sub
    (widen (h.increased r n) (Nat.zero_le _) (by omega) (by omega))

variable [DecidableEq ι]
lemma z_next (n : ℕ) :
    Terms (term C (s+1) (k+2) (n+2*(k+2)) p) (payment ι p k C.price f₀ n)
      ((transfer C k).residual (W ι) R.X z₀ n) := by
  have a := vertical_cost (h.increased r n) r le_rfl
  exact (widen a.neg le_rfl le_rfl
    (by omega : n+1+2*k+1≤n+2*(k+2))).enlarge (Nat.le_add_left ..)

variable [Nonempty ι]
omit [DecidableEq ι] in
lemma inc_mark (n : ℕ) : (transfer C k).increment z₀ n ∈ marked ι R.Index :=
  keeps (h.z (n+1)) (by omega) (by omega) (h.cz _)

theorem step : Induction C (s+1) (k+2) (payment ι p k C.price f₀)
    ((transfer C k).correct y₀ z₀) ((transfer C k).residual (W ι) R.X z₀) := by
  have z (n) : (transfer C k).residual (W ι) R.X z₀ n ∈ marked ι R.Index :=
    AddSubgroup.neg_mem _ (marked_vert R.X (h.inc_mark r _))
  exact ⟨h.trial.next _ R.np (fun m => correction (h.z m) (h.errors m)),h.y_next r,h.z_next r,
    (fun _ => AddSubgroup.sub_mem _ (h.cy _) (h.inc_mark r _)),z,
    fun n i _ => no_origin (h.z_next r n) (z n) i⟩

end Induction
end HaefligerThurston.Sheets
