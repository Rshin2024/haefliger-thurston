import FiniteDirect.Order
import FiniteDirect.GermRealization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The pointed space in the finite-regularity Haefliger--Thurston conjecture.

The source is the fat realization of the topological groupoid of
germs of Cʳ local diffeomorphisms for the fixed positive order r.
The target is the fat realization of the one-object
groupoid of continuous invertible real linear maps. The explicit
path construction is a homotopy fiber of the derivative map.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev BGamma (n : ℕ) := (gamma (Model n)).Space
abbrev BGL (n : ℕ) := (bar (FiniteGerms.GL (Model n))).Space

def normalBundle (n : ℕ) : C(BGamma n,BGL n) := (normal (Model n)).realize
def origin (n : ℕ) : BGamma n := (gamma (Model n)).point (atVertex 0 0)
def vertex (n : ℕ) : BGL n := (bar (FiniteGerms.GL (Model n))).point (neutral _ 0)

lemma normal_origin (n : ℕ) : normalBundle n (origin n) = vertex n :=
  congrArg (bar (FiniteGerms.GL (Model n))).point (normal_atVertex (0 : Model n) 0)

abbrev HomotopyFiber {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A,B)) (b : B) :=
  {z : A × C(I,B) // z.2 0 = p z.1 ∧ z.2 1 = b}

abbrev Framed (n : ℕ) := HomotopyFiber (normalBundle n) (vertex n)

def basepoint (n : ℕ) : Framed n :=
  ⟨(origin n,ContinuousMap.const _ (vertex n)),(normal_origin n).symm,rfl⟩

end FiniteOrderTools.FiniteGerms
