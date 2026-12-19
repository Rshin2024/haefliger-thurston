import DiagramTorusMean
import FourierLifts

/-! The vertex projection and section for the actual torus group.
On the small tuples the section uses the affine Euclidean formula. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Smooth AffinePlot.Sheets Prefix.Phase
variable {ι X : Type} [Fintype ι] {n : ℕ}
open scoped Classical

namespace Torus
open Fourier
open scoped HaefligerThurston.Refinement.Tuples

def actionOf (ι : Type) [Fintype ι] : Actual ι →* Function.End (UnitAddTorus ι) where
  toFun g x := g.val x
  map_one' := rfl
  map_mul' _ _ := rfl

def style (ι : Type) [Fintype ι] := (mean ι).style (actionOf ι)

lemma right : (style ι).Right := (mean ι).equivariant _

def totalChains (ι : Type) [Fintype ι] := shape (actionOf ι)

def projection (ι : Type) [Fintype ι] := forget (actionOf ι)

def splitting (ι : Type) [Fintype ι] : Wall.Split (projection ι) := (style ι).split

lemma section_apply (v : Fin n → Lifts ι) (w : stdSimplex ℝ (Fin n))
    (x : Space ι) (h : ∀ i j, ‖action (v i) x - action (v j) x‖ < 1/2) :
    (style ι).sectionAt (Bary.ofWeights (fun i => (torus ι).ρ (v i)) w) (project x) =
      project (∑ i, w.val i • action (v i) x) := by
  let u := fun i => action (v i) x
  change center (Bary.ofWeights (fun i => descend (v i) (project x)) w) = _
  have e : (fun i => descend (v i) (project x)) = project ∘ u :=
    funext (fun i => descend_project (v i) _)
  rw [e]
  exact mean_formula u w h

lemma two_point (x y : Space ι) (e : ‖x-y‖ < 1/2) (a : Fin n → Bool)
    (w : stdSimplex ℝ (Fin n)) :
    (mean ι).blend (Bary.ofWeights a w) (project x) (project y) =
      project (∑ i, w.val i • (if a i then y else x)) := by
  let f := fun i => if a i then y else x
  change center (Bary.ofWeights (fun i => if a i then project y else project x) w) = _
  have p : (fun i => if a i then project y else project x) = project ∘ f := by
    funext i
    simp only [f,Function.comp_apply]
    split <;> rfl
  rw [p]
  refine mean_formula f _ ?_
  intro i j
  have k : ‖y-x‖ < 1/2 := (norm_sub_rev _ _).trans_lt e
  unfold f
  split <;> split <;> first | exact e | exact k | simp

end Torus
end HaefligerThurston.Diagram
