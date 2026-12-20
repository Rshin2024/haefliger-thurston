import Ortho.BarTurn
import Mathlib.Topology.Homotopy.Equiv

/-!
# A strong deformation retraction of the fat linear bar onto the orthogonal bar

The weights are retained throughout. The homotopy fixes every orthogonal
string, including the object vertex.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction
open scoped Topology unitInterval
open Hur (S insert)
variable {n k : ℕ}

abbrev BO (n : ℕ) := (bar (orthogonal n)).Space

def pole (n : ℕ) : BO n := (bar (orthogonal n)).point (neutral _ 0)

def inclusionMap (n : ℕ) : Diagram.Transform (bar (orthogonal n)) (bar (G n)) where
  app k := ⟨forget,forget_cont n k⟩
  respects _ _ _ := rfl

def inclusion (n : ℕ) : C(BO n,BGL n) := (inclusionMap n).realize

lemma inclusion_cell (t : S k) (U : Orthogonals n k) :
    inclusion n ((bar (orthogonal n)).cell t U) = (bar (G n)).cell t (forget U) := rfl

lemma inclusion_pole (n : ℕ) : inclusion n (pole n) = vertex n := rfl

def reduceCell (n : ℕ) (p : (bar (G n)).Pieces) : BO n :=
  (bar (orthogonal n)).cell p.2.1 (normalize p.2.1 p.2.2)

lemma reduce_face (n : ℕ) (a b : (bar (G n)).Pieces) (h : (bar (G n)).Glue a b) :
    reduceCell n a = reduceCell n b := by
  cases h with
  | face i t A =>
    exact ((bar (orthogonal n)).cell_glue i t _).trans
      (congrArg ((bar (orthogonal n)).cell t) (normalize_face t A i).symm)

def reduction (n : ℕ) : C(BGL n,BO n) :=
  ⟨Quot.lift _ (reduce_face n),continuous_quot_lift (reduce_face n) (by
    apply continuous_sigma_iff.mpr
    intro k
    exact ((bar (orthogonal n)).cell_continuous k).comp
      (continuous_fst.prodMk (normalize_cont continuous_fst continuous_snd)))⟩

lemma reduction_cell (t : S k) (A : Matrices n k) :
    reduction n ((bar (G n)).cell t A) = (bar (orthogonal n)).cell t (normalize t A) := rfl

theorem retraction (z : BO n) : reduction n (inclusion n z) = z := by
  induction z using Quot.ind with
  | mk p => exact congrArg ((bar (orthogonal n)).cell p.2.1) (normalize_forget p.2.1 p.2.2)

lemma reduction_vertex (n : ℕ) : reduction n (vertex n) = pole n := retraction (pole n)

theorem embedding (n : ℕ) : Topology.IsEmbedding (inclusion n) := by
  apply Topology.IsEmbedding.of_comp (inclusion n).continuous (reduction n).continuous
  have eq : reduction n ∘ inclusion n = id := funext retraction
  rw [eq]
  exact .id

def cellPath (n : ℕ) (p : (bar (G n)).Pieces) : C(I,BGL n) :=
  ⟨fun s => (bar (G n)).cell p.2.1 (turn p.2.1 p.2.2 s),
    ((bar (G n)).cell_continuous p.1).comp
      (continuous_const.prodMk (turn_cont continuous_const continuous_const continuous_id))⟩

lemma path_face (n : ℕ) (a b : (bar (G n)).Pieces) (h : (bar (G n)).Glue a b) :
    cellPath n a = cellPath n b := by
  cases h with
  | face i t A =>
    apply ContinuousMap.ext
    intro s
    exact ((bar (G n)).cell_glue i t _).trans
      (congrArg ((bar (G n)).cell t) (turn_face t A i s).symm)

def motion (n : ℕ) : C(BGL n,C(I,BGL n)) :=
  ⟨Quot.lift _ (path_face n),continuous_quot_lift (path_face n) (by
    apply continuous_sigma_iff.mpr
    intro k
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((bar (G n)).cell_continuous k).comp
      (continuous_fst.fst.prodMk (turn_cont continuous_fst.fst
        continuous_fst.snd continuous_snd)))⟩

lemma motion_cell (t : S k) (A : Matrices n k) (s : I) :
    motion n ((bar (G n)).cell t A) s = (bar (G n)).cell t (turn t A s) := rfl

lemma motion_zero (z : BGL n) : motion n z 0 = z := by
  induction z using Quot.ind with
  | mk p => exact congrArg ((bar (G n)).cell p.2.1) (turn_start p.2.1 p.2.2)

lemma motion_one (z : BGL n) :
    motion n z 1 = inclusion n (reduction n z) := by
  induction z using Quot.ind with | mk p => rfl

lemma motion_fixed (z : BO n) (s : I) :
    motion n (inclusion n z) s = inclusion n z := by
  induction z using Quot.ind with
  | mk p => exact congrArg ((bar (G n)).cell p.2.1) (turn_fixed p.2.1 p.2.2 s)

lemma motion_vertex (n : ℕ) (s : I) : motion n (vertex n) s = vertex n :=
  motion_fixed (pole n) s

def retractHomotopy (n : ℕ) : (ContinuousMap.id (BGL n)).HomotopyRel
    ((inclusion n).comp (reduction n)) (Set.range (inclusion n)) where
  toFun p := motion n p.2 p.1
  continuous_toFun := ((motion n).continuous.comp continuous_snd).eval continuous_fst
  map_zero_left := motion_zero
  map_one_left := motion_one
  prop' := by rintro s _ ⟨z,rfl⟩; exact motion_fixed z s

def equivalence (n : ℕ) : ContinuousMap.HomotopyEquiv (BGL n) (BO n) where
  toFun := reduction n
  invFun := inclusion n
  left_inv := ⟨(retractHomotopy n).toHomotopy.symm⟩
  right_inv := by
    have e : (reduction n).comp (inclusion n) = ContinuousMap.id (BO n) :=
      ContinuousMap.ext retraction
    rw [e]

end HaefligerThurston.Geometric.OrthoReduction
