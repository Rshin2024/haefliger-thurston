import FourierSlotRooms
/-!
# Seam identifications avoid all finite rooms in both charts
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes


def Wall (M : Localize.Markers ι N) (R : Set ι) (z : Space ι) :=
  ∃ p : Probe M R, project z ∈ collarAt p.val.1 (Graph.center N p.val.2) (width N)

def seam (M : Localize.Markers ι N) (R : Set ι) (x y : Space ι) :=
  ∃ v : Deck ι, y=x+v.val ∧ (∀i∉R,v.val i=0) ∧ Wall M R x

omit [Fintype ι] in
lemma misses {c : Code M R} (h : z∈cell a (width N) c) (p : Probe M R) (k : ℤ) :
    width N < |z p.val.1-Graph.center N p.val.2-k| := by
  have u := h.2 p
  rw [Set.mem_Ioo,bottom] at u
  by_cases e : k ≤ (c p).val-1
  · have w : (k:ℝ)≤(c p).val-1 := by exact_mod_cast e
    exact lt_of_lt_of_le (by linarith :
      width N < z p.val.1-Graph.center N p.val.2-k) (le_abs_self _)
  have v : ((c p).val:ℝ)≤k := by exact_mod_cast (show ((c p).val:ℤ)≤k by omega)
  exact lt_of_lt_of_le (by linarith :
    width N < -(z p.val.1-Graph.center N p.val.2-k)) (neg_le_abs _)

lemma wall_out (h : Wall M R z) : z∉(rooms M a R).total := by
  rintro hz
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hz
  obtain ⟨p,x,hx,he⟩ := h
  obtain ⟨k,hk⟩ := Graph.integers (x:=z p.val.1) hx.symm
  have v := misses (c:=c.val) (a:=a) hc p k
  rw [hk,show z p.val.1-Graph.center N p.val.2-(z p.val.1-x) =
    x-Graph.center N p.val.2 by ring] at v
  exact v.not_ge he

lemma seam_out {x y : Space ι} (e : seam M R x y) :
    x∉(rooms M a R).total ∧ y∉(rooms M a R).total := by
  obtain ⟨v,rfl,_,h⟩ := e
  refine ⟨wall_out h,wall_out ?_⟩
  obtain ⟨p,u⟩ := h
  exact ⟨p,by rw [add_comm,project_deck];exact u⟩

lemma seen {x y : Space ι} (e : seam M R x y) :
    ∃ v : Space ι, y=x+v ∧ (x,v)∈reserved M R := by
  obtain ⟨v,rfl,h,p,u⟩ := e
  have k : width N≤band N/4 := (width_bound _).le
  exact ⟨v.val,rfl,v.property,h,p.val,p.property.1,p.property.2,Localize.collar_mono k u⟩

open Placement.Linear (Model)
variable {X : Model} {A : FiniteSlot.Action X} {J : Type}

def system (T : FiniteSlot.Equations A J) (M : Localize.Markers ι N) (a : ι→ℝ)
    (R : Set ι) (i : J→ι) : FiniteSlot.System A (Space ι) J where
  tail := T
  seam := seam M R
  sheet j := stripAt a (i j)

lemma allows (T : FiniteSlot.Equations A J) (M : Localize.Markers ι N) (a : ι→ℝ)
    {i : J→ι} (e : ∀j,i j∈R) :
    (system T M a R i).Allows (rooms M a R).total :=
  ⟨fun _ _ h => seam_out h,fun j => strip (e j)⟩

end Boxes

end HaefligerThurston.Fourier.Slot
