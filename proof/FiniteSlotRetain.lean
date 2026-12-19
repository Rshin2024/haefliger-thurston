import FiniteSlotZero

/-!
# Imposing one more, outer gap on a marked chain group
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {P : Sector (slotAction E)} {U V S : Set E}

lemma Gap.from_sheet {x y : Plot E n} (h : Gap U x) (e : U ⊆ S) (k : Look S x y) :
    Gap U y := by
  obtain ⟨K,hk,s,q⟩ := h
  exact ⟨K,hk,s,fun t z hz he => fixed_transfer (k z (e hz)) (fun u => q u z hz he) t⟩

namespace System

variable (D : System A E J) (H : J → AddSubgroup (FreeAbelianGroup W))
  {z : Col W (slots E M)}

def position (P : Sector (slotAction E)) (U : Set E) :=
  D.system H (impose P (withGap U)) (see Uᶜ)

lemma to_inner (U V : Set E) (P : Sector (slotAction E)) (n : ℕ) :
    (D.position H (impose P (withGap V)) U).fit n ≤ (D.position H P U).fit n := by
  intro z hz
  obtain ⟨a,b,c,p⟩ := (D.mem H).mp hz
  exact (D.mem H).mpr ⟨a,b,c,fun w =>
    span_mono (fun _ h => ⟨h.1.1,h.2⟩) (p w)⟩

lemma to_outer (e : U ⊆ V) (P : Sector (slotAction E)) (n : ℕ) :
    (D.position H (impose P (withGap V)) U).fit n ≤ (D.position H P V).fit n := by
  intro z hz
  obtain ⟨a,b,c,p⟩ := (D.mem H).mp hz
  exact (D.mem H).mpr ⟨fun w => supported_larger _ e (a w),b,c,
    fun w => span_mono (fun _ h => h.1) (p w)⟩

lemma retain_self (h : z ∈ (D.position H P V).fit n) : (retain M V n).comp z = z := by
  obtain ⟨_,_,e,p⟩ := (D.mem H).mp h
  exact AddMonoidHom.ext (fun w => retain_id (e w) (span_mono (fun _ h => h.2) (p w)))

lemma retain_position (s : IsCompact (closure U)) (k : closure U ⊆ V)
    (e : ∀ j, V ⊆ D.sheet j) (h : z ∈ (D.position H P U).fit n) :
    (retain M V n).comp z ∈ (D.position H (impose P (withGap V)) U).fit n := by
  obtain ⟨a,b,c,p⟩ := (D.mem H).mp h
  have hb (w) := (drop A E).ker_block (c w)
  refine (D.mem H).mpr ⟨?_,?_,fun w => retain_drop A (hb w),?_⟩
  · intro w
    exact retain_test _ (fun _ _ hxy =>
      ⟨fun g => g.transfer hxy s k,fun g => g.transfer ((Look.equiv _).symm hxy) s k⟩) (a w)
  · intro j w hw
    exact retain_test _ (fun _ _ hxy => ⟨fun g => g.from_sheet (e j) hxy,
      fun g => g.from_sheet (e j) ((Look.equiv _).symm hxy)⟩) (b j w hw)
  intro w
  have hp := retain_span (U:=V) (impose P (withGap U)) (p w)
  exact span_mono (fun _ g => ⟨⟨g.1.1,g.2⟩,g.1.2⟩)
    (span_both hp (retain_gap (hb w)))

theorem positions_intersection (s : IsCompact (closure U)) (k : closure U ⊆ V)
    (e : ∀ j, V ⊆ D.sheet j) (P : Sector (slotAction E)) (n : ℕ) :
    (D.position H P U).fit n ⊓ (D.position H P V).fit n =
      (D.position H (impose P (withGap V)) U).fit n := by
  refine le_antisymm ?_ (le_inf (D.to_inner H _ _ _ _) (D.to_outer H
    (subset_closure.trans k) _ _))
  intro z hz
  exact D.retain_self H hz.2 ▸ D.retain_position H s k e hz.1

end System
end HaefligerThurston.FiniteSlot
