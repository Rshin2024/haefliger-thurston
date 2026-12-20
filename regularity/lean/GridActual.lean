import GridIdentity
import FourierGaugeDiagram
import FourierGraphEval

/-! Passage from simplex parameters to all barycenters of a finite
set, and from actual torus realizations to the group-valued subspace. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X : Type} {n : ℕ}

namespace Bary

def mass (t : Bary (Fin n)) (i : Fin n) :=
  t.eval (fun j => if j=i then 1 else 0)

lemma mass_eval (t : Bary (Fin n)) (f : Fin n → ℝ) :
    ∑ i, t.mass i * f i = t.eval f := by
  obtain ⟨k,v,w,rfl⟩ := t.by_weights
  dsimp only [mass,ofWeights]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

def asPoint (t : Bary (Fin n)) : stdSimplex ℝ (Fin n) :=
  ⟨t.mass,by
    intro i
    obtain ⟨k,v,w,rfl⟩ := t.by_weights
    dsimp only [mass,ofWeights]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (w.property.1 j)
      (by split <;> simp)),by
    simpa only [mul_one,t.constant] using t.mass_eval (fun _ => 1)⟩

lemma recovery (t : Bary (Fin n)) (v : Fin n → X) :
    ofWeights v t.asPoint = t.map v := Bary.ext (funext (fun f => t.mass_eval (f ∘ v)))

end Bary
namespace Grid

open Smooth AffinePlot.Sheets Fourier Fourier.Gauge Refinement.Tuples
variable {ι : Type} [Fintype ι]

def actual (ι : Type) [Fintype ι] : Evaluation (UnitAddTorus ι) (Actual ι) :=
  ⟨Fourier.Graph.eval,Fourier.Graph.constant,Fourier.Graph.right⟩

lemma injects : Function.Injective (Torus.actionOf ι) :=
  fun _ _ h => Subtype.ext (Equiv.ext fun x => congrFun h x)

def torusFamily (w : AffinePlot.Point n → Lifts ι) : Family (model (Actual ι)) (Fin (n+1)) where
  vertex i := (torus ι).ρ (w (Bary.atPoint i).asPoint)
  value t := (torus ι).ρ (w t.asPoint)
  valid _ := rfl

lemma recover_plot {F : Plots ι X} {v : Fin (n+1) → X} {w : AffinePlot.Point n → Lifts ι}
    (h : Tracks F v w) :
    (inclusion (Torus.actionOf ι)).send (torusFamily w) = F.pull v := by
  have a (t : Bary (Fin (n+1))) :
      Torus.actionOf ι ((torus ι).ρ (w t.asPoint)) = F.value (t.map v) := by
    rw [←Bary.recovery]
    funext x
    obtain ⟨y,rfl⟩ : ∃ y, Prefix.Phase.project y=x := ⟨_,project_rep x⟩
    exact (descend_project _ y).trans (h _ y).symm
  apply Family.ext
  · funext i
    apply injects
    exact (a (Bary.atPoint i)).trans (F.valid (v i))
  · exact funext a

end Grid
end HaefligerThurston.Diagram
