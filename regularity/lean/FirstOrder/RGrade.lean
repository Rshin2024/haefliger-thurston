import FirstOrder.RData
import FirstOrder.GStage
import FirstOrder.MPadding

/-! A positioned time family is graded in the simultaneous slot complex.
An address in a nonempty list covers every occurrence contributing to
that list, so the uniform incidence budget suffices independently of the
total width at each time. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools FiniteOrderTools.Paths
open FiniteOrderTools.Placement.Linear FiniteOrderTools.Refinement.Tuples

variable {n p R D : ℕ} {I : Type} {M : ℕ → ℕ} {y : Fam (X n I).A}

private def atomAt (n : ℕ) (I : Type) (p : ℕ) (a : Key) (z : (X n I).A) : Prop :=
  a.deg ≤ p + 1 ∧
    ∃ T : Arr n I (p + 1 - a.deg), Time.Size a.i T ∧ z = Model.red (M := X n I) T

private lemma atom_item {a : Key} {q r : ℕ} {x : Time.A n I}
    (hqr : q + r = p+1) (hlen : a.l.length = q+1) (hx : Time.Item p a.i r x) :
    Terms (atomAt n I p a) 1 (readPair a.h (x a.i)) := by
  rcases hx.2 with ⟨T, hs, rfl⟩ | ⟨k, hk, T, hs, rfl⟩
  · rw [Time.V_apply, ite_eq_left rfl]
    cases ht : a.h with
    | false =>
      have hd : a.deg = q := by simp [Key.deg, hlen, ht]
      apply Terms.single
      refine ⟨by omega, ?_⟩
      rw [show p+1-a.deg = r by omega]
      exact ⟨T, hs, rfl⟩
    | true => exact Terms.empty
  · rw [Time.H_apply, ite_eq_left rfl]
    cases ht : a.h with
    | false => exact Terms.empty
    | true =>
      have hd : a.deg = q+1 := by simp [Key.deg, hlen, ht]
      apply Terms.single
      refine ⟨by omega, ?_⟩
      rw [show p+1-a.deg = k by omega]
      exact ⟨T, hs.mono, rfl⟩

private def extractAt (n : ℕ) (I : Type) (a : Key) :
    Pos.Row Addr (Time.A n I) →+ (X n I).A where
  toFun x := readPair a.h (x a.l a.i)
  map_zero' := by cases h : a.h <;> rfl
  map_add' _ _ := by cases h : a.h <;> rfl

private lemma paid_entry {a : Key} {c : Addr} (hc : c ∈ a.l) {m : ℕ}
    {v : Pos.Row Addr (Time.A n I)} {b : Budget Addr}
    (hv : Paid Pos.gen ((Time.stage n I p).Term a.i (p+1) R m) (fun t => charge t.1) b v) :
    Terms (atomAt n I p a) (b (some c)) (extractAt n I a v) := by
  induction hv with
  | zero => rw [map_zero]; exact Terms.empty
  | @one t ht =>
    obtain ⟨q, r, hqr, hl, hx⟩ := ht
    change Terms _ _ (readPair a.h (Pos.gen t a.l a.i))
    rw [Pos.gen]
    by_cases he : a.l = t.1
    · have hlen : a.l.length = q+1 := by rw [he]; exact hl.1
      have hct : c ∈ t.1 := he ▸ hc
      rw [he, Finsupp.single_eq_same, charge, ticket_fee, ite_eq_left hct]
      exact atom_item hqr hlen hx
    · rw [Finsupp.single_eq_of_ne he, Finsupp.zero_apply]
      cases h : a.h <;> exact Terms.empty
  | neg _ ih => rw [map_neg]; exact ih.neg
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | raise _ le ih => exact ih.enlarge (le _)

private lemma entry_terms (hy : (Time.stage n I p).Mixed (p+1) R D M y) (a : Key) :
    Terms (atomAt n I p a) D (entry y a) := by
  by_cases he : a.l = []
  · unfold entry
    rw [he, hy.nonempty a.i, Finsupp.zero_apply]
    cases h : a.h <;> exact Terms.empty
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ he
  exact paid_entry hc (hy a.i)

theorem entry_degree (hy : (Time.stage n I p).Mixed (p+1) R D M y) (a : Key)
    (ha : entry y a ≠ 0) : a.deg ≤ p+1 := by
  by_contra hn
  have h := (entry_terms hy a).mem (⊥ : AddSubgroup (X n I).A)
    (fun _ h => (hn h.1).elim)
  exact ha (AddSubgroup.mem_bot.mp h)

theorem entry_grade (hy : (Time.stage n I p).Mixed (p+1) R D M y) (a : Key) :
    entry y a ∈ (X n I).grade (p+1-a.deg) := by
  apply (entry_terms hy a).mem
  rintro _ ⟨_, T, _, rfl⟩
  exact Model.red_mem _

theorem level_support (hy : (Time.stage n I p).Mixed (p+1) R D M y) (j : ℕ) (a : Key)
    (ha : level y j a ≠ 0) :
    a.deg = j ∧ a.l ≠ [] ∧ a.l ∈ (y a.i).support ∧ j ≤ p+1 := by
  have hd : a.deg = j := by
    by_contra h
    exact ha (ite_eq_right h)
  rw [level, ite_eq_left hd] at ha
  have hs : a.l ∈ (y a.i).support := by
    apply Finsupp.mem_support_iff.mpr
    intro h
    simp [entry, readPair, h] at ha
  exact ⟨hd, (hy.support a.i a.l hs).1, hs, hd ▸ entry_degree hy a ha⟩

theorem level_terms (hy : (Time.stage n I p).Mixed (p+1) R D M y) (j : ℕ) (a : Key) :
    Terms (fun z => ∃ T : Arr n I (p+1-j), Time.Size a.i T ∧ z = Model.red (M := X n I) T)
      D (level y j a) := by
  rw [level]
  split
  · rename_i he
    rw [← he]
    exact (entry_terms hy a).relax fun _ h => h.2
  · exact Terms.empty

/-- Only finitely many active keys occur up to each fixed time. -/
theorem level_finite (hy : (Time.stage n I p).Mixed (p+1) R D M y) (j m : ℕ) :
    {a : Key | level y j a ≠ 0 ∧ a.i ≤ m}.Finite := by
  let atTime (i : ℕ) : Finset Key :=
    ((y i).support ×ˢ (Finset.univ : Finset Bool)).image (fun z => ⟨i,z.1,z.2⟩)
  apply ((Finset.range (m+1)).biUnion atTime).finite_toSet.subset
  rintro a ⟨ha, hi⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨a.i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
  have hl := (level_support hy j a ha).2.2.1
  exact Finset.mem_image.mpr ⟨(a.l,a.h), Finset.mem_product.mpr ⟨hl, Finset.mem_univ _⟩, rfl⟩

theorem level_below (hy : (Time.stage n I p).Mixed (p+1) R D M y) :
    Assembly.Below (p+1) (level y) := by
  intro j hj
  funext a
  by_contra h
  exact hj.not_ge (level_support hy j a h).2.2.2

/-- The position and time degrees together give the horizontal degree.
The complementary array degrees can be realized simultaneously in the slots. -/
theorem level_degree {n p : ℕ} {I : Type} [Countable I] {y : Fam (X n I).A}
    {R D : ℕ} {M : ℕ → ℕ} (hy : (Time.stage n I p).Mixed (p+1) R D M y) :
    level y ∈ FiniteOrderTools.Assembly.degree (fun _ => slots n I Key) (p+1) :=
  ⟨fun j => project_terms (level y j) Key.i (level_finite hy j) (level_terms hy j),
    level_below hy⟩

end HTFirst.R
