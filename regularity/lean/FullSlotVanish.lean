import FullSlotErased

/-!
# Restoration of all finite slots for lower and selected vanishing

Only the ordinary Euclidean hypothesis and cofinite spectator inputs
are required here. There is no hypothesis on the complementary full
models in the final statements.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly

variable {M : Model} {A : Action M} {I E B J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite J] [Finite B] {D : Full I E B J A} {n p : ℕ}
  {H : J → AddSubgroup (FreeAbelianGroup W)} {z : Col W D.model}

theorem from_tail [Finite W] (low : Basis.AcyclicBelow (ordinary E).complex p) (hn : n ≤ p)
    (choice : n < p ∨ ∃ j, H j = ⊤)
    (prior : ∀ i, 0 < i → i < n → D.tests.Fills i)
    (ht : Subsingleton ((D.tail.domain H).C.H n)) :
    Subsingleton ((D.tests.domain H).C.H n) := by
  let C := (D.tests.domain H).C
  apply (C.vanishes n).mpr
  intro z hz
  obtain ⟨v,hv,ev⟩ := ((D.tail.domain H).C.vanishes n).mp ht (project_cycle hz)
  obtain ⟨w,hw,ew⟩ := D.lift hv
  have hb : D.model.d.comp w ∈ C.bounds n := ⟨w,hw,rfl⟩
  have hc := (C.cycles n).sub_mem hz (C.bounds_le n hb)
  have he : D.project.linear.comp (z-D.model.d.comp w) = 0 := by
    rw [AddMonoidHom.comp_sub,← D.project_d,ew]
    exact sub_eq_zero.mpr ev.symm
  have hs := finite_kernel low hn choice prior hc he
  exact (sub_add_cancel z _).symm ▸ (C.bounds n).add_mem hs hb

theorem fills (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i) (hn : n < p) :
    D.tests.Fills n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hW H
    by_cases e : 0 < n
    · exact from_tail low hn.le (.inl hn)
        (fun i _ hi => ih i hi (hi.trans hn)) (tail n e hn W H)
    obtain rfl : n = 0 := by omega
    apply ((D.tests.domain H).C.vanishes _).mpr
    intro z hz
    rw [columns_zero _ _ z ((D.tests.domain H).small _ hz.1)]
    exact AddSubgroup.zero_mem _

theorem selected_vanish [Finite W] (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (ht : Subsingleton ((D.tail.domain H).C.H p)) (j : J) (he : H j = ⊤) :
    Subsingleton ((D.tests.domain H).C.H p) :=
  from_tail low le_rfl (.inr ⟨j,he⟩) (fun _ _ hn => fills low tail hn) ht

theorem selected_three [Finite W] (hd : 2 ≤ Module.finrank ℝ E)
    (tail : ∀ i, 0 < i → i < 3 → D.tail.Fills i)
    (ht : Subsingleton ((D.tail.domain H).C.H 3)) (j : J) (he : H j = ⊤) :
    Subsingleton ((D.tests.domain H).C.H 3) :=
  selected_vanish (ordinary_low_three hd) tail ht j he

end HaefligerThurston.FiniteSlot.Full
