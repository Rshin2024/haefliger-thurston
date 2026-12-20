import Range.RCuts

/-! # A contraction compatible with every spatial erasure

First sum the binary homotopies over one insertion at a time. Then
diagonalize against the commuting projections, using both complementary
summands at each step. Finally discard the single-atom part of the input.
All projection identities are used on reduced grades only. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.Placement.Linear
open scoped Classical

variable {L : Model} {A : Type} {p : ℕ} {C : Cuts L A}

/-- The input provided by the binary splitting along a single atom. -/
structure BinaryData (C : Cuts L A) (p : ℕ) where
  K : A → (L.A →+ L.A)
  grade : ∀ (a : A) {q} {x : L.A}, x ∈ L.grade q → K a x ∈ L.grade (q+1)
  eq : ∀ (a : A) {q} {x : L.A}, 0 < q → q ≤ p → x ∈ L.grade q →
    L.d (K a x) + K a (L.d x) =
      x - (C.keep {a}).linear x - (C.keep ({a} : Set A)ᶜ).linear x

namespace BinaryData

private def Raises (H : L.A →+ L.A) : Prop :=
  ∀ {q} {x : L.A}, x ∈ L.grade q → H x ∈ L.grade (q+1)

private def Solves (C : Cuts L A) (p : ℕ) (H : L.A →+ L.A) : Prop :=
  ∀ {q} {x : L.A}, q ≤ p → x ∈ L.grade q → C.Mixed x →
    L.d (H x) + H (L.d x) = x

private def Respects (C : Cuts L A) (H : L.A →+ L.A) (S : Set A) : Prop :=
  ∀ {q} {x : L.A}, x ∈ L.grade q →
    (C.keep S).linear (H x) = H ((C.keep S).linear x)

private lemma swap (C : Cuts L A) (S T : Set A) {q} {x : L.A} (hx : x ∈ L.grade q) :
    (C.keep S).linear ((C.keep T).linear x) =
    (C.keep T).linear ((C.keep S).linear x) := by
  rw [C.inter S T hx, C.inter T S hx, Set.inter_comm]

private lemma twice (C : Cuts L A) (S : Set A) {q} {x : L.A} (hx : x ∈ L.grade q) :
    (C.keep S).linear ((C.keep S).linear x) = (C.keep S).linear x := by
  rw [C.inter S S hx, Set.inter_self]

private lemma keep_mixed (C : Cuts L A) (S : Set A) {q} {x : L.A}
    (hx : x ∈ L.grade q) (m : C.Mixed x) : C.Mixed ((C.keep S).linear x) := by
  intro a
  rw [swap C _ _ hx, m a, map_zero]

private lemma sub_mixed (C : Cuts L A) (S : Set A) {q} {x : L.A}
    (hx : x ∈ L.grade q) (m : C.Mixed x) : C.Mixed (x - (C.keep S).linear x) := by
  intro a
  rw [map_sub, m a, keep_mixed C S hx m a, sub_zero]

/-- The terms of the binary identity telescope on a mixed input. -/
private lemma raw (d : BinaryData C p) (S : Finset A) :
    ∃ H : L.A →+ L.A, Raises (L := L) H ∧
      ∀ {q} {x : L.A}, q ≤ p → x ∈ L.grade q → C.Mixed x →
        L.d (H x) + H (L.d x) = (C.keep (S : Set A)).linear x := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_⟩
    · intro q x _
      exact (L.grade (q+1)).zero_mem
    · intro q x _ hx _
      rw [Finset.coe_empty, C.empty hx]
      simp
  | @insert a S ha ih =>
    obtain ⟨H, g, eq⟩ := ih
    let U : Set A := ↑(insert a S)
    have first : {a} ∩ U = ({a} : Set A) := by
      exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (by simp [U]))
    have rest : ({a} : Set A)ᶜ ∩ U = (S : Set A) := by
      ext z
      simp only [U, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Finset.mem_coe, Finset.mem_insert]
      exact ⟨fun ⟨ne,h⟩ => h.resolve_left ne, fun h => ⟨fun e => ha (e ▸ h), Or.inr h⟩⟩
    refine ⟨H + (d.K a).comp (C.keep U).linear, ?_, ?_⟩
    · intro q x hx
      exact AddSubgroup.add_mem _ (g hx) (d.grade a ((C.keep U).grade hx))
    · intro q x hq hx hm
      cases q with
      | zero =>
        rw [L.grade_zero, AddSubgroup.mem_bot] at hx
        subst x
        simp
      | succ q =>
        rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
          AddMonoidHom.add_apply, AddMonoidHom.comp_apply, add_add_add_comm,
          eq hq hx hm, ← (C.keep U).commute x,
          d.eq a (Nat.succ_pos q) hq ((C.keep U).grade hx),
          C.inter _ _ hx, C.inter _ _ hx, first, rest, hm a, sub_zero,
          add_comm, sub_add_cancel]

private lemma exists_raw [Finite A] (d : BinaryData C p) :
    ∃ H : L.A →+ L.A, Raises (L := L) H ∧ Solves C p H := by
  let := Fintype.ofFinite A
  obtain ⟨H, g, eq⟩ := d.raw Finset.univ
  refine ⟨H, g, ?_⟩
  intro q x hq hx hm
  rw [eq hq hx hm, Finset.coe_univ, C.all hx]

/-- Retain the two diagonal blocks of H for the splitting P + (1-P). -/
private def diag (C : Cuts L A) (S : Set A) (H : L.A →+ L.A) : L.A →+ L.A :=
  let P := (C.keep S).linear
  let Q := AddMonoidHom.id L.A - P
  P.comp (H.comp P) + Q.comp (H.comp Q)

private lemma diag_apply (C : Cuts L A) (S : Set A) (H : L.A →+ L.A) (x : L.A) :
    diag C S H x =
      (C.keep S).linear (H ((C.keep S).linear x)) +
        (H (x - (C.keep S).linear x) -
          (C.keep S).linear (H (x - (C.keep S).linear x))) := rfl

variable {H : L.A →+ L.A}

private lemma diag_grade (C : Cuts L A) (S : Set A) (g : Raises (L := L) H) :
    Raises (L := L) (diag C S H) := by
  intro q x hx
  have e := g (AddSubgroup.sub_mem _ hx ((C.keep S).grade hx))
  rw [diag_apply]
  exact AddSubgroup.add_mem _ ((C.keep S).grade (g ((C.keep S).grade hx)))
    (AddSubgroup.sub_mem _ e ((C.keep S).grade e))

private lemma diag_eq (S : Set A) (eq : Solves C p H) : Solves C p (diag C S H) := by
  intro q x hq hx hm
  have e := eq hq ((C.keep S).grade hx) (keep_mixed C S hx hm)
  have f := eq hq (AddSubgroup.sub_mem _ hx ((C.keep S).grade hx)) (sub_mixed C S hx hm)
  rw [(C.keep S).commute x] at e
  rw [map_sub L.d, (C.keep S).commute x] at f
  rw [diag_apply, diag_apply, map_add L.d, map_sub L.d,
    (C.keep S).commute, (C.keep S).commute, add_add_add_comm,
    ← map_add (C.keep S).linear, e, sub_add_sub_comm, ← map_add (C.keep S).linear,
    f, map_sub (C.keep S).linear, twice C S hx, sub_self, sub_zero, add_comm, sub_add_cancel]

private lemma diag_self (C : Cuts L A) (S : Set A) (g : Raises (L := L) H) :
    Respects C (diag C S H) S := by
  intro q x hx
  have e := g (AddSubgroup.sub_mem _ hx ((C.keep S).grade hx))
  rw [diag_apply, diag_apply, map_add (C.keep S).linear, map_sub (C.keep S).linear,
    twice C S (g ((C.keep S).grade hx)), twice C S e, sub_self, add_zero,
    twice C S hx, sub_self, map_zero, map_zero, sub_zero, add_zero]

private lemma diag_other (S : Set A) (g : Raises (L := L) H) {U : Set A}
    (h : Respects C H U) : Respects C (diag C S H) U := by
  intro q x hx
  have e := AddSubgroup.sub_mem _ hx ((C.keep S).grade hx)
  rw [diag_apply, diag_apply, map_add (C.keep U).linear, map_sub (C.keep U).linear,
    swap C U S (g ((C.keep S).grade hx)), swap C U S (g e),
    h ((C.keep S).grade hx), h e, map_sub (C.keep U).linear, swap C U S hx]

/-- Since the set of atoms is finite, diagonalizing over all masks
takes finitely many steps and does not use division. -/
private lemma diagonalize [Finite A] (d : BinaryData C p) (F : Finset (Set A)) :
    ∃ H : L.A →+ L.A, Raises (L := L) H ∧ Solves C p H ∧
      ∀ S ∈ F, Respects C H S := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨T, g, eq⟩ := d.exists_raw
    exact ⟨T, g, eq, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert S F _ ih =>
    obtain ⟨T, g, eq, comm⟩ := ih
    refine ⟨diag C S T, diag_grade C S g, diag_eq S eq, ?_⟩
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | h
    · exact diag_self C _ g
    · exact diag_other S g (comm U h)

private lemma all_masks [Finite A] (d : BinaryData C p) :
    ∃ H : L.A →+ L.A, Raises (L := L) H ∧ Solves C p H ∧
      ∀ S, Respects C H S := by
  let := Fintype.ofFinite A
  obtain ⟨T, g, eq, comm⟩ := d.diagonalize Finset.univ
  exact ⟨T, g, eq, fun S => comm S (Finset.mem_univ S)⟩

/-- Precompose with the complements of individual atom projections.
Each such complement fixes the mixed chains and their differentials. -/
private lemma trim [Finite A] (d : BinaryData C p) (F : Finset A) :
    ∃ H : L.A →+ L.A, Raises (L := L) H ∧ Solves C p H ∧
      (∀ S, Respects C H S) ∧
      ∀ a ∈ F, ∀ {q} {x : L.A}, x ∈ L.grade q → H ((C.keep {a}).linear x) = 0 := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨T, g, eq, comm⟩ := d.all_masks
    exact ⟨T, g, eq, comm, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a F _ ih =>
    obtain ⟨T, g, eq, comm, single⟩ := ih
    let H := T.comp (AddMonoidHom.id L.A - (C.keep {a}).linear)
    have app (x : L.A) : H x = T (x - (C.keep {a}).linear x) := rfl
    have cut {q} {x : L.A} (hx : x ∈ L.grade q) :
        x - (C.keep {a}).linear x ∈ L.grade q :=
      AddSubgroup.sub_mem _ hx ((C.keep {a}).grade hx)
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro q x hx
      exact g (cut hx)
    · intro q x hq hx hm
      rw [app, app, ← (C.keep {a}).commute x, hm a, map_zero, sub_zero, sub_zero]
      exact eq hq hx hm
    · intro S q x hx
      rw [app, app, comm S (cut hx), map_sub (C.keep S).linear, swap C S _ hx]
    · intro b hb q x hx
      rw [app]
      rcases Finset.mem_insert.mp hb with rfl | h
      · rw [twice C _ hx, sub_self, map_zero]
      · rw [swap C {a} {b} hx, ← map_sub (C.keep {b}).linear]
        exact single b h (cut hx)

end BinaryData

/-- A simultaneous integral contraction on the mixed summand of a
finite partition, from one binary homotopy per atom. -/
theorem nonempty_contract [Finite A] (d : BinaryData C p) : Nonempty (Contract C p) := by
  let := Fintype.ofFinite A
  obtain ⟨T, g, eq, comm, single⟩ := d.trim Finset.univ
  exact ⟨⟨T, g, comm, fun a => single a (Finset.mem_univ a), eq⟩⟩

end HTRange.R
