import FullSlotTransfer

/-!
# Eliminating an arbitrary finite set of exceptions by telescoping

The difference between the current cycle and the result of clearing
one coordinate has zero projection onto its complementary slots.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly

variable {M : Model} {A : Action M} {I E B J W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Full I E B J A} {n p : ℕ} {H : J → AddSubgroup (FreeAbelianGroup W)}
  {z : Col W D.model}

lemma clear_cycle (s : Finset I) (h : z ∈ (D.tests.domain H).C.cycles n) :
    (D.clear s).linear.comp z ∈ (D.tests.domain H).C.cycles n :=
  ((D.keeps s).map H).onCycles _ h

lemma clear_bounds (s : Finset I) (h : z ∈ (D.tests.domain H).C.bounds n) :
    (D.clear s).linear.comp z ∈ (D.tests.domain H).C.bounds n :=
  ((D.keeps s).map H).onBounds _ h

lemma project_cycle (h : z ∈ (D.tests.domain H).C.cycles n) :
    D.project.linear.comp z ∈ (D.tail.domain H).C.cycles n :=
  (D.respects.map H).onCycles _ h

lemma clear_diff (i : I) (z : Col W D.model) :
    (D.clear {i}).linear.comp (z - (D.clear {i}).linear.comp z) = 0 := by
  classical
  rw [AddMonoidHom.comp_sub,D.clear_comp_union,Finset.union_idempotent,sub_self]

lemma split_cycle (i : I) (h : z ∈ (D.tests.domain H).C.cycles n)
    (e : (D.clear {i}).linear.comp z = 0) :
    (D.split i).linear.comp z ∈ ((D.oneSlot i).full H (D.room i).total).C.cycles n :=
  ⟨D.split_fit i h.1 e,((push W (D.split i)).onCycles n
    ⟨(D.tests.domain H).small n h.1,h.2⟩).2⟩

lemma unsplit_bounds (i : I)
    (h : (D.split i).linear.comp z ∈ ((D.oneSlot i).full H (D.room i).total).C.bounds n) :
    z ∈ (D.tests.domain H).C.bounds n := by
  obtain ⟨v,hv,e⟩ := h
  obtain ⟨y,hy,_,rfl⟩ := D.unsplit i hv
  refine ⟨y,hy,push_injective W (D.split_inj i) ?_⟩
  have g := (push W (D.split i)).commute _ _ ((D.tests.domain H).small _ hy)
  exact g.symm.trans e

lemma telescope {S : AddSubgroup (Col W D.model)} {s : Finset I}
    (pres : ∀ t, ∀ x ∈ S, (D.clear t).linear.comp x ∈ S)
    {G : AddSubgroup (Col W D.model)}
    (step : ∀ i, ∀ x ∈ S, (D.clear {i}).linear.comp x = 0 → x ∈ G)
    (hz : z ∈ S) (h : (D.clear s).linear.comp z = 0) : z ∈ G := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    have e : z = 0 := AddMonoidHom.ext (fun w =>
      (D.clear_empty (z w)).symm.trans (DFunLike.congr_fun h w))
    rw [e]
    exact G.zero_mem
  | @insert i s _ ih =>
    have hk := pres {i} z hz
    have e : (D.clear s).linear.comp ((D.clear {i}).linear.comp z) = 0 := by
      rw [D.clear_comp_union,Finset.union_comm,Finset.singleton_union]
      exact h
    have x := step i _ (S.sub_mem hz hk) (clear_diff i z)
    exact (sub_add_cancel z _).symm ▸ G.add_mem x (ih hk e)

variable [FiniteDimensional ℝ E] [Finite W] [Finite B]

theorem finite_kernel (low : Basis.AcyclicBelow (ordinary E).complex p) (hn : n ≤ p)
    (choice : n < p ∨ ∃ j, H j = ⊤)
    (prior : ∀ i, 0 < i → i < n → D.tests.Fills i)
    (hz : z ∈ (D.tests.domain H).C.cycles n) (h : D.project.linear.comp z = 0) :
    z ∈ (D.tests.domain H).C.bounds n := by
  obtain ⟨s,hs⟩ := D.kernel (fun w => D.tests.compact.ker_grade (hz.1.1 w)) h
  apply telescope (S:=(D.tests.domain H).C.cycles n) (fun t _ => clear_cycle t) _ hz hs
  intro i x hx he
  have v := System.from_ordinary (D.allows i)
    (fun j hj e => D.rest_fills i (prior j hj e)) low hn choice
  exact unsplit_bounds i ((((D.oneSlot i).full H (D.room i).total).C.vanishes n).mp v
    (split_cycle i hx he))

end HaefligerThurston.FiniteSlot.Full
