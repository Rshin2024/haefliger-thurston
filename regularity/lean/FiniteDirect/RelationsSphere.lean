import FiniteDirect.RelationsPolynomial

/-! The oriented singular chain of a spherical realization. -/
noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteTransport
open scoped Topology

variable {Y A : Type} [TopologicalSpace Y] {k q : ℕ}

def facet (f : C(Edge k,Y)) (i : Fin (k+2)) : C(Δ k,Y) :=
  ⟨fun a => f (facePoint i a), f.continuous.comp
      ((cover k).continuous.comp (continuous_const.prodMk continuous_id))⟩

def fundamental (f : C(Edge k,Y)) : (Above.sing Y).Ch k :=
  ∑ i : Fin (k+2), (-1 : ℤ)^i.val • (Above.sing Y).gen (facet f i)

namespace Poly

def body (g : A → C(Δ q,Y)) : Set (Tests A q → ℝ) :=
  Set.range (fun z : A × Δ q => marks g (g z.1) z.2.val)

theorem body_mem (g : A → C(Δ q,Y)) (a : A) (x : Δ q) :
    marks g (g a) x.val ∈ body g := ⟨(a,x),rfl⟩

end Poly
end FiniteDirect.Recovery.Relations
