import FiniteDirect.RelationsSphere
import FiniteDirect.StripHomology

/-!
# The signed spherical chain is a cycle

Apply a linear map to the integral identity d² = 0 on the full tuple.
Only double faces occur after that identity is expanded. Their parameter
maps land in the boundary, so arbitrary tuples away from the boundary
require no choice of a value in the target space.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteTransport Strip
open scoped Topology

variable {Y : Type} [TopologicalSpace Y] {k : ℕ}

namespace DoubleFace

abbrev domain (k : ℕ) := Obj.tuples (Fin (k+3))
def root (k : ℕ) : (domain k).simplex (k+2) := id

def lands (x : (domain k).simplex k) : Prop :=
  ∀ a : Δ k, Rim (stdSimplex.map x a)

def view (x : (domain k).simplex k) (h : lands x) : C(Δ k,Edge (k+1)) :=
  ⟨fun a => ⟨stdSimplex.map x a,h a⟩,(stdSimplex.continuous_map x).subtype_mk _⟩

open Classical in
def push (f : C(Edge (k+1),Y)) : (domain k).Ch k →ₗ[ℤ] (Above.sing Y).Ch k :=
  Finsupp.linearCombination ℤ (fun x =>
    if h : lands x then (Above.sing Y).gen (f.comp (view x h)) else 0)

theorem push_on (f : C(Edge (k+1),Y)) (x : (domain k).simplex k) (h : lands x) :
    push f ((domain k).gen x) = (Above.sing Y).gen (f.comp (view x h)) := by
  rw [push,Obj.gen,Finsupp.linearCombination_single,one_smul,dite_eq_left h]

def twice (i : Fin (k+3)) (j : Fin (k+2)) : (domain k).simplex k :=
  (domain k).face j ((domain k).face i (root k))

theorem twice_eq (i : Fin (k+3)) (j : Fin (k+2)) (a : Δ k) :
    stdSimplex.map (twice i j) a = Hur.insert i (Hur.insert j a) := by
  change stdSimplex.map (i.succAbove ∘ j.succAbove) a =
    stdSimplex.map i.succAbove (stdSimplex.map j.succAbove a)
  rw [stdSimplex.map_comp_apply]

theorem push_twice (f : C(Edge (k+1),Y)) (i : Fin (k+3)) (j : Fin (k+2)) :
    push f ((domain k).gen ((domain k).face j ((domain k).face i (root k)))) =
      (Above.sing Y).gen ((Above.sing Y).face j (facet f i)) := by
  have h : lands (twice i j) := fun a => ⟨i,by rw [twice_eq,insert_zero]⟩
  change push f ((domain k).gen (twice i j)) = _
  rw [push_on f _ h]
  apply congrArg (Above.sing Y).gen
  apply ContinuousMap.ext
  intro a
  exact congrArg f (Subtype.ext (twice_eq i j a))

end DoubleFace

theorem fundamental_cycle (f : C(Edge (k+1),Y)) :
    (Above.sing Y).d k (fundamental f) = 0 := by
  have e := congrArg (DoubleFace.push f)
    ((DoubleFace.domain k).d_sq ((DoubleFace.domain k).gen (DoubleFace.root k)))
  simp only [Obj.d_gen,map_sum,map_zsmul,DoubleFace.push_twice,map_zero] at e
  simp only [fundamental,map_sum,map_zsmul,Obj.d_gen]
  exact e

end FiniteDirect.Recovery.Relations
