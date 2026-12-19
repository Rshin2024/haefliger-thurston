import FiniteSlotSystem

/-!
# Binary fragmentation inside the finite-exception kernel

The same homotopy is used in the compact quotient, in the projection
to all the other slots and for all spectator rows on selected sheets.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.System
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter Diagram.Grid Trees
open FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m k : ℕ} {K : Set E} {D : System A E J} {H : J → AddSubgroup (FreeAbelianGroup W)}
  {U : Rooms I E} {z : Col W (slots E M)}

def dropLaw (A : Action M) (a : List (Weight E)) : Law A a where
  toTest := drop A E
  apply _ _ _ e := ⟨True.intro,congrArg (fun y => A.sample y _) e.2⟩

variable [Finite I] [FiniteDimensional ℝ E]

theorem bands [NeZero m] (T : Nest U K) (h : D.Allows U.total)
    {V : AddSubgroup (slots E M).A} (hf : Fragmentation A (T.selectors m) V n k)
    (hc : IsCompact K) (hz : z ∈ (D.full H U.total).fit n) (hv : ∀ w, z w ∈ V)
    (hs : ∀ w, z w ∈ ((see Kᶜ).product D.tail.compact).ker n) :
    (Trees.hom A (T.selectors m) k).comp z ∈ (D.full H U.total).fit (n+1) ∧
      ∀ i : Fin m, (Trees.part A (T.selectors m) i k).comp z ∈
        (D.atGap H (T.center i).total).fit n := by
  obtain ⟨_,b,e,p⟩ := (D.mem H).mp hz
  let C := Condition.periodic A (T.good m) D.seam (fun x y ex =>
    T.matching m (h.1 x y ex).1 (h.1 x y ex).2)
  have co (w) := hf.labels C _ (hv w) (p w)
  have mo (w) := hf.kernel (D.tail.compact.region (T.good m) Kᶜ) _ (hv w) (hs w)
  have so (j) (w) (hw : w ∈ H j) :=
    hf.kernel ((D.tail.sheet j).region (T.good m) (D.sheet j)) _ (hv w) (b j w hw)
  have fo (w) := hf.kernel (dropLaw A (T.selectors m).weights) _ (hv w) (e w)
  constructor
  · refine (D.mem H).mpr ⟨?_,fun j w hw => (so j w hw).1,fun w => (fo w).1,
      fun w => (co w).1⟩
    intro w
    exact supported_mark D.tail.compact hc
      (T.begin.trans (subset_closure.trans (T.contained _))) (mo w).1
  intro i
  refine (D.mem H).mpr ⟨fun w => supported_larger D.tail.compact (T.encloses _)
    ((mo w).2 i),fun j w hw => (so j w hw).2 i,fun w => (fo w).2 i,?_⟩
  intro w
  exact span_both ((co w).2 i)
    (span_mono (fun _ he => T.gap i he) (hf.gap _ (hv w) i))

lemma hom_identity [NeZero m] (T : Nest U K)
    {V : AddSubgroup (slots E M).A} (hf : Fragmentation A (T.selectors m) V n k)
    (hv : ∀ w, z w ∈ V) :
    (slots E M).d.comp ((Trees.hom A (T.selectors m) k).comp z) +
      (Trees.hom A (T.selectors m) k).comp ((slots E M).d.comp z) =
      z - ∑ i : Fin m, (Trees.part A (T.selectors m) i k).comp z := by
  apply AddMonoidHom.ext
  intro w
  rw [AddMonoidHom.sub_apply,AddMonoidHom.finsetSum_apply]
  exact hf.formula _ (hv w)

end HaefligerThurston.FiniteSlot.System
