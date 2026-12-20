import FiniteDirect.Order
import FiniteDirect.ReadCutMove
import FiniteDirect.LiftFrameCone
import Mathlib.Topology.PartitionOfUnity

/-!
# A finite atlas read from a family of frames

Only the choice of a finite partition uses compactness. The subsequent
deformation works on any space with a specified finite weighting.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval
open Hur (S)
open Filter

variable {X : Type} [TopologicalSpace X] {n m : ℕ}

structure Weighting (b : X → BGamma n) (m : ℕ) where
  r : IX m → ℝ
  w : C(X,S m)
  support : ∀ i, closure {x | (w x).val i ≠ 0} ⊆
    {x | Live (gamma (Model n)) (r i) (b x)}

lemma finite_weights [CompactSpace X] [T2Space X] (b : C(X,BGamma n)) :
    ∃ m, Nonempty (Weighting b m) := by
  classical
  let U := fun r => {x | Live (gamma (Model n)) r (b x)}
  have ho (r : ℝ) : IsOpen (U r) := (isOpen_live _ r).preimage b.continuous
  have hc : Set.univ ⊆ ⋃ r, U r := fun x _ => Set.mem_iUnion.mpr (exists_live _ (b x))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  -- Add a harmless dummy index so that even the empty space is covered.
  let r : IX s.card → ℝ := Fin.cases 0 (fun i => (s.equivFin.symm i).val)
  have hsub : Set.univ ⊆ ⋃ i, U (r i) := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := Set.mem_iUnion₂.mp (hs hx)
    refine Set.mem_iUnion.mpr ⟨(s.equivFin ⟨q,hq⟩).succ,?_⟩
    simpa [r] using hxq
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i => U (r i)) (fun i => ho _) hsub
  let w : C(X,S s.card) :=
    ⟨fun x => ⟨fun i => f i x, fun i => f.nonneg i x, by
      simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (Set.mem_univ x)⟩,
      Continuous.subtype_mk (continuous_pi fun i => (f i).continuous) _⟩
  exact ⟨s.card,⟨r,w,hf⟩⟩

/-- A germ map and a compatible frame at every live cut. -/
structure Family (n : ℕ) (X : Type) [TopologicalSpace X] where
  b : C(X,BGamma n)
  F : ∀ x, Frame (normalBundle n (b x))
  hM : ∀ r, ContinuousOn (fun x => (F x).M r)
    {x | Live (bar (Axes n)) r (normalBundle n (b x))}

namespace Family
variable (A : Family n X)

def point : C(X,Framed n) :=
  ⟨fun x => (A.F x).point,Frame.continuous_point A.F A.b.continuous A.hM⟩

lemma cm (r : ℝ) : ContinuousOn (fun x => (A.F x).M r)
    {x | Live (gamma (Model n)) r (A.b x)} :=
  (A.hM r).mono (fun _ h => (live_normal _ _ _).mpr h)

lemma agrees {x : X} {r s : ℝ}
    (hr : Live (gamma (Model n)) r (A.b x)) (hs : Live (gamma (Model n)) s (A.b x)) :
    derivative (arrow (Model n) r s (A.b x)) * (A.F x).M r = (A.F x).M s := by
  rw [derivative_arrow hr hs]
  exact (A.F x).agrees ((live_normal _ _ _).mpr hr) ((live_normal _ _ _).mpr hs)

def cover (R : Weighting A.b m) : FramedCover n m X where
  U i := {x | Live (gamma (Model n)) (R.r i) (A.b x)}
  isOpen _ := (isOpen_live _ _).preimage A.b.continuous
  v i x := obj (Model n) (R.r i) (A.b x)
  a i j x := arrow (Model n) (R.r i) (R.r j) (A.b x)
  M i x := (A.F x).M (R.r i)
  cv _ _ h := ((obj_continuous h).comp A.b.continuous.continuousAt).continuousWithinAt
  ca _ _ _ h := ((arrow_continuous h.1 h.2).comp A.b.continuous.continuousAt).continuousWithinAt
  cM i := A.cm (R.r i)
  source _ _ _ h g := src_arrow h g
  target _ _ _ h g := tgt_arrow h g
  identity _ _ h := arrow_self h
  product _ _ _ _ h g d := arrow_product h g d
  frame _ _ _ h g := A.agrees h g
  w := R.w
  support := R.support

end Family
end FiniteOrderTools.FiniteGerms.ReadCut
