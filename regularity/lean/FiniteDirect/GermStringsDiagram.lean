import FiniteDirect.Order
import FiniteDirect.GermStringsFace
import FiniteDirect.GermRealization

/-!
# The nerve diagrams using only adjacent arrows

The spaces are the subspace of composable k-tuples with vertices and
the product of k copies of a topological group. Faces delete the
specified vertex, composing any two edges separated by this vertex.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology
namespace Nerve

variable {k m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {G : Type} [Group G]

variable [TopologicalSpace G] [IsTopologicalGroup G]

def pathFace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : IX (k+1)) :
    C(Paths E (k+1),Paths E k) :=
  ⟨fun x => edges (restrictΓ E p.succAbove (expand x)),
    (edges_cont _).comp ((restrictΓ E _).continuous.comp (expand_cont _))⟩

lemma pathFace_formula (p : IX (k+1)) (x : Paths E (k+1)) :
    (pathFace E p x).val =
      (x.val.1 ∘ p.succAbove,omitAt x.val.2 (merge x) p) := by
  refine Prod.ext rfl ?_
  exact (edges_face (expand x) p).trans (by rw [edges_expand])

def groupFace (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : IX (k+1)) :
    C((Fin (k+1) → G),Fin k → G) :=
  ⟨fun x => edgesG (restrictG G p.succAbove (expandG x)),
    (continuous_edgesG _ _).comp ((restrictG G _).continuous.comp (groupHomeo G _).symm.continuous)⟩

omit [FiniteDirect.Regularity] in
lemma groupFace_formula (p : IX (k+1)) (x : Fin (k+1) → G) :
    groupFace G p x = omitAt x (mergeG x) p :=
  (edgesG_face (expandG x) p).trans (by rw [edgesG_expand])

lemma pathFace_edges (p : IX (k+1)) (x : Strings E (k+1)) :
    pathFace E p (edges x) = edges (restrictΓ E p.succAbove x) := by
  change edges (restrictΓ E p.succAbove (expand (edges x))) = _
  rw [expand_edges]

omit [FiniteDirect.Regularity] in
lemma groupFace_edges (p : IX (k+1)) (x : Lists G (k+1)) :
    groupFace G p (edgesG x) = edgesG (restrictG G p.succAbove x) := by
  change edgesG (restrictG G p.succAbove (expandG (edgesG x))) = _
  rw [expandG_edges]

def composable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Diagram where
  obj := Paths E
  face _ := pathFace E

def powers (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Diagram where
  obj k := Fin k → G
  face _ := groupFace G

def differentiate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    C(Paths E k,Fin k → FiniteGerms.GL E) :=
  ⟨fun x i => derivative (x.val.2 i),continuous_pi fun i =>
    continuous_derivative.comp ((continuous_apply i).comp continuous_subtype_val.snd)⟩

lemma derivative_edges (x : Strings E k) :
    differentiate E k (edges x) = edgesG (normalSimplex E k x) := rfl

lemma normal_coordinates (x : Strings E k) :
    groupHomeo (FiniteGerms.GL E) k (normalSimplex E k x) =
      differentiate E k (germHomeo E k x) := rfl

lemma differentiate_face (p : IX (k+1)) (x : Paths E (k+1)) :
    differentiate E k (pathFace E p x) =
      groupFace (FiniteGerms.GL E) p (differentiate E (k+1) x) := by
  obtain ⟨a,rfl⟩ := (germEquiv E (k+1)).surjective x
  change differentiate E k (pathFace E p (edges a)) =
    groupFace (FiniteGerms.GL E) p (differentiate E (k+1) (edges a))
  rw [pathFace_edges,derivative_edges,derivative_edges,groupFace_edges,natural]

def adjacentNormal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Diagram.Transform (composable E) (powers (FiniteGerms.GL E)) where
  app := differentiate E
  respects _ p x := differentiate_face p x

end Nerve
end FiniteOrderTools.FiniteGerms
