import FiniteDirect.RecoveryBoundaryCoordinate
import Mathlib.Topology.PartitionOfUnity

/-!
# A finite framed atlas on a boundary of compatible local readings

The entries are the value and spatial derivative at zero. Each transition
is the ratio of two germs based at zero. The full first-integral law on
the original boundary holds for every representative of each transition.
-/

noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ} {u : Fin (k+2) → Cell n k}

namespace Boundary

structure Patches (u : Fin (k+2) → Cell n k) (m : ℕ) where
  φ : IX m → View n k
  smooth : ∀ i, ContDiff ℝ order (φ i)
  w : C(Edge k,S m)
  support : ∀ i, closure {x | (w x).val i ≠ 0} ⊆ domain u (φ i)

/-- Finite subcover followed by a subordinate partition. A repeated
label in position zero allows indexing by the standard simplex. -/
theorem finite_patches (h : ∀ x, Nonempty (LocalRead u x)) :
    ∃ m, Nonempty (Patches u m) := by
  classical
  let : CompactSpace (Edge k) := ⟨by
    rw [← Set.range_eq_univ.mpr (cover_quotient k).surjective]
    exact isCompact_range (cover k).continuous⟩
  let P := fun x => Classical.choice (h x)
  let U := fun x => domain u (P x).φ
  have ho (x) : IsOpen (U x) := domain_open _ _
  have hc : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,domain_base (P x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let v : Edge k := facePoint 0 (stdSimplex.vertex 0)
  let b : IX s.card → Edge k := Fin.cases v (fun i => (s.equivFin.symm i).val)
  have hsub : univ ⊆ ⋃ i, U (b i) := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hs hx)
    refine mem_iUnion.mpr ⟨(s.equivFin ⟨q,hq⟩).succ,?_⟩
    simpa [b] using hxq
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => U (b i)) (fun i => ho _) hsub
  let w : C(Edge k,S s.card) :=
    ⟨fun x => ⟨fun i => f i x,fun i => f.nonneg i x,by
      simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)⟩,
      Continuous.subtype_mk (continuous_pi fun i => (f i).continuous) _⟩
  exact ⟨s.card,⟨fun i => (P (b i)).φ,fun i => (P (b i)).smooth,w,hf⟩⟩

namespace Patches
open Nerve

variable (p : Patches u m)

def atlas : FramedCover n m (Edge k) where
  U i := domain u (p.φ i)
  isOpen _ := domain_open _ _
  v i x := Above.tip (coord (p.φ i) x)
  a i j x := Above.ratio (coord (p.φ i) x) (coord (p.φ j) x)
  M i x := derivative (Above.pin (coord (p.φ i) x))
  cv i _ h := (tip_continuous (p.smooth i) h).continuousWithinAt
  ca i j _ h := (ratio_continuous (p.smooth i) (p.smooth j) h.1 h.2).continuousWithinAt
  cM i _ h := (frame_continuous (p.smooth i) h).continuousWithinAt
  source _ _ _ _ _ := Above.ratio_start _ _
  target i j x _ _ :=
    ((Above.leg (coord (p.φ i) x)).ratio (Above.leg (coord (p.φ j) x))).finish
  identity i x _ := congrArg Link.val (Link.ratio_self (Above.leg (coord (p.φ i) x)))
  product i j l x _ _ _ := Link.ratio_witness (Above.leg (coord (p.φ i) x))
    (Above.leg (coord (p.φ j) x)) (Above.leg (coord (p.φ l) x))
  frame _ _ _ _ _ := Above.ratio_derivative _ _
  w := p.w
  support := p.support

def trace : Trace u p.atlas p.atlas.U where
  φ := p.φ
  smooth := p.smooth
  reads _ _ h := (in_domain h).1
  value i _ h := (local_coord (p.smooth i) h).tip_eq.symm
  frame i _ h := (local_coord (p.smooth i) h).derivative_eq.symm
  change i j x hi hj g hg := by
    obtain ⟨ha,e⟩ := hg
    exact ratio_change (p.smooth i) (p.smooth j) hi hj g ha e

end Patches
end Boundary

/-- A boundary with local first integrals has a finite framed cover
whose full active atlas reads the given germs on every incident facet. -/
theorem boundary_atlas {u : Fin (k+2) → Cell n k}
    (h : ∀ x, Nonempty (LocalRead u x)) :
    ∃ m, ∃ d : FramedCover n m (Edge k), Nonempty (Trace u d d.U) := by
  obtain ⟨m,⟨p⟩⟩ := Boundary.finite_patches h
  exact ⟨m,p.atlas,⟨p.trace⟩⟩

end FiniteDirect.Recovery
