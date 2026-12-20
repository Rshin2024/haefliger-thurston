import FirstOrder.AFitsMono
import FirstOrder.AJoint

/-! A finite collection of chains admits a common budget separately in each slot. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n : ℕ} {I : Type}

theorem fits_exists (z : (X n I).A) :
    ∃ P : I → ℝ, (∀ i, 1 ≤ P i) ∧ z ∈ Fits (n := n) P := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨fun _ => 1, fun _ => le_rfl, AddSubgroup.zero_mem _⟩
  | neg _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    exact ⟨P,hP,AddSubgroup.neg_mem _ h⟩
  | add _ _ ha hb =>
    obtain ⟨P,hP,h⟩ := ha
    obtain ⟨Q,_,h'⟩ := hb
    refine ⟨fun i => max (P i) (Q i), fun i => (hP i).trans (le_max_left _ _), ?_⟩
    exact AddSubgroup.add_mem _ (fits_mono (fun _ => le_max_left _ _) h)
      (fits_mono (fun _ => le_max_right _ _) h')
  | of u =>
    obtain ⟨k, x⟩ := u
    change Arr n I k at x
    choose P hP hf using fun i => fit_exists (x.val i)
    exact ⟨P,hP,gen_fits x hf⟩

theorem fits_finset_exists (s : Finset (X n I).A) :
    ∃ P : I → ℝ, (∀ i, 1 ≤ P i) ∧ ∀ z ∈ s, z ∈ Fits (n := n) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert z s _ ih =>
    obtain ⟨P,hP,hz⟩ := fits_exists z
    obtain ⟨Q,_,hQ⟩ := ih
    refine ⟨fun i => max (P i) (Q i), fun i => (hP i).trans (le_max_left _ _), ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hs
    · exact fits_mono (fun _ => le_max_left _ _) hz
    · exact fits_mono (fun _ => le_max_right _ _) (hQ y hs)

end HTFirst.A
