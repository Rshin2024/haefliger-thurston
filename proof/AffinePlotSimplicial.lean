import AffinePlotChains
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The smooth simplicial set of compact plots

All maps in the simplex category, including degeneracy maps, act
by affine pullback followed by normalization at the last vertex.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot
open CategoryTheory Simplicial

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

def simplicial : SSet.{0} where
  obj s := Plot E s.unop.len
  map f := ↾fun σ => σ.pull (fun i => corner (f.unop.toOrderHom i))
  map_id s := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact Plot.pull_identity σ
  map_comp {s t u} f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    change σ.pull _ = (σ.pull _).pull _
    rw [Plot.pull_comp]
    simp only [bary_corner]
    rfl

variable {E}

lemma face_eq {n : ℕ} (i : Fin (n+2)) (σ : Plot E (n+1)) :
    (simplicial E).δ i σ = σ.face i := rfl

end HaefligerThurston.AffinePlot
