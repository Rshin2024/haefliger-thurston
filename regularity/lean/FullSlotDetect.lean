import FullSlotSpliceProduct
import FullSlotScalar

/-!
# Projection to individual slot chains through the comparison range
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Assembly
open ThinArray.Slit (Included into)

variable {V I : Type} [AddCommGroup V] {X : Complex V} {n p : ℕ}
  {Y Z : Domain X}

lemma mask_square (e : Included Y Z) (U : Masks X I) (h : Y.Respects U)
    (k : Z.Respects U) (S : Set I) (x : Y.C.H n) :
    (into e).map n (((Y.masks U h).cut S).map n x) =
      ((Z.masks U k).cut S).map n ((into e).map n x) := by
  obtain ⟨v,rfl⟩ := Y.C.cls_surj n x
  rfl

lemma Computes.detect (c : Computes Y Z p) (hn : n ≤ p)
    (U : Masks X I) (h : Y.Respects U) (k : Z.Respects U)
    (d : (Y.masks U h).Detect n) : (Z.masks U k).Detect n := by
  intro S z a b
  obtain ⟨x,rfl⟩ := (c.compare n hn).2 z
  have he : x = 0 := by
    apply d S
    · apply (c.compare n hn).1
      rw [mask_square c.inside U h k,map_zero]
      exact a
    apply (c.compare n hn).1
    rw [mask_square c.inside U h k,map_zero]
    exact b
  rw [he,map_zero]

namespace Splicing

open Placement.Linear (Model)
open Placement.Linear.Model Refinement

variable {M : Model} {A : Action M} {E B J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Full I E B J A}
  {U : Splicing D} {T : Test D.action}

def Respects.sourceIso (h : U.Respects T) (low : Basis.AcyclicBelow T.source.C (n+1)) :
    T.source.C.H (n+1) ≃+ (U.slots T.source h.source).Q.H (n+1) :=
  (U.slots _ _).comparison _ (h.detect low)

lemma Respects.target_detect (h : U.Respects T) (low : Basis.AcyclicBelow T.source.C (n+1))
    (c : Computes T.source T.target p) (hn : n+1 ≤ p) :
    (T.target.masks U.masks h.target).Detect (n+1) :=
  c.detect hn U.masks h.source h.target (h.detect low)

def Respects.targetIso (h : U.Respects T) (low : Basis.AcyclicBelow T.source.C (n+1))
    (c : Computes T.source T.target p) (hn : n+1 ≤ p) :
    T.target.C.H (n+1) ≃+ (U.slots T.target h.target).Q.H (n+1) :=
  (U.slots _ _).comparison _ (h.target_detect low c hn)

lemma observed (H : Equations D.action J) (h : U.Respects H.compact)
    (k : ∀ j, U.Respects (H.sheet j)) :
    H.observed.Respects U.masks := by
  intro S n z hz
  exact ⟨h.target S _ _ hz.1,AddSubgroup.mem_iInf.mpr fun j =>
    (k j).target S _ _ (AddSubgroup.mem_iInf.mp hz.2 j)⟩

end Splicing
end HaefligerThurston.FiniteSlot
