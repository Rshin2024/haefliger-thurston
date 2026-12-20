import FullSlotTensor

/-!
# Specializing the one-slot comparison to the unselected kernel

A full family may provide extra sheets even when no selected test is
imposed. The zero subgroup of rows gives exactly that interpretation.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Set Filter FreeAbelianGroup Assembly

variable {M : Model} {A : Action M} {I E B J W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n p : ℕ}

def Equations.bare (Q : Equations A J) : Equations A Empty :=
  ⟨Q.compact,fun j => isEmptyElim j⟩

lemma Equations.Fills.bare {Q : Equations A J} (h : Q.Fills n) : Q.bare.Fills n := by
  intro W hW H
  have e : H = zeroRows Empty W := funext (fun j => isEmptyElim j)
  rw [e,zero_rows]
  have t := h W (zeroRows J W)
  rw [zero_rows] at t
  exact t

def System.bare (D : System A E J) : System A E Empty where
  tail := D.tail.bare
  seam := D.seam
  sheet j := isEmptyElim j

lemma System.bare_full (D : System A E J) (U : Set E) (W : Type) :
    D.full (zeroRows J W) U = D.bare.full (zeroRows Empty W) U := by
  have e : (D.full (zeroRows J W) U).fit = (D.bare.full (zeroRows Empty W) U).fit := by
    funext k
    apply le_antisymm
    · intro z hz
      obtain ⟨a,_,b,c⟩ := (D.mem _).mp hz
      exact (D.bare.mem _).mpr ⟨a,fun j => isEmptyElim j,b,c⟩
    intro z hz
    obtain ⟨a,_,b,c⟩ := (D.bare.mem _).mp hz
    refine (D.mem _).mpr ⟨a,?_,b,c⟩
    intro j w hw
    rw [AddSubgroup.mem_bot.mp hw,map_zero]
    exact AddSubgroup.zero_mem _
  cases h : D.full (zeroRows J W) U
  cases k : D.bare.full (zeroRows Empty W) U
  rw [h,k] at e
  exact Domain.mk.injEq _ _ _ _ _ _ |>.mpr e

namespace Full

variable {D : Full I E B J A}

def single (D : Full I E B J A) (W : Type) (i : I) :=
  (D.oneSlot i).full (zeroRows J W) (D.room i).total

theorem single_comparison [FiniteDimensional ℝ E] [Finite W] [Finite B] [Finite J]
    (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i) (i : I) :
    Computes (core W (D.others i).model (D.room i).total) (D.single W i) p := by
  rw [single,System.bare_full]
  exact System.compact_comparison _ ⟨D.apart i,fun j => isEmptyElim j⟩
    (fun k _ hk => (D.rest_fills i (fills low tail hk)).bare) low

lemma target_fit {z : Col W D.model} :
    z ∈ (tensor W D.tests.compact.target).fit n ↔ z ∈ D.tests.fit (zeroRows J W) n := by
  rw [← zero_rows]
  rfl

lemma split_target {z : Col W D.model} (hz : z ∈ (tensor W D.tests.compact.target).fit n)
    (i : I) (e : (D.clear {i}).linear.comp z = 0) :
    (D.split i).linear.comp z ∈ (D.single W i).fit n :=
  D.split_fit i (target_fit.mp hz) e

lemma unsplit_target {i : I} {z : Col W D.model}
    (h : (D.split i).linear.comp z ∈ (D.single W i).C.bounds n) :
    z ∈ (tensor W D.tests.compact.target).C.bounds n := by
  rw [← zero_rows]
  exact unsplit_bounds _ h

end Full
end HaefligerThurston.FiniteSlot
