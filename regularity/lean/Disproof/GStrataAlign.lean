import FiniteDirect.ReadCutBasic
import Mathlib.Order.WellFounded

/-! Rational interior cuts recover the ordered positive barycentric weights. -/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools FiniteOrderTools.FiniteGerms ReadCut
open Hur (S Rim)

private lemma weight_pos {k : ℕ} {t : S k} (ht : ¬ Rim t) (i : IX k) :
    0 < t.val i :=
  lt_of_le_of_ne (t.property.1 i) (fun e => ht ⟨i, e.symm⟩)

private lemma left_strict {k : ℕ} {t : S k} (ht : ¬ Rim t) :
    StrictMono (left t) := by
  -- The imported inequality carries an unused regularity parameter.
  let _ : FiniteDirect.Regularity := ⟨0⟩
  intro i j hij
  exact (lt_add_of_pos_right _ (weight_pos ht i)).trans_le (right_le_left t hij)

private lemma match_intervals {k m : ℕ} {t : S k} {u : S m}
    (ht : ¬ Rim t) (hu : ¬ Rim u)
    (h : ∀ r : ℚ, ∀ i : IX k, At t r i → ∃ j : IX m,
      At u r j ∧ (left t i, t.val i) = (left u j, u.val j)) :
    ∃ f : IX k → IX m, StrictMono f ∧ ∀ i, t.val i = u.val (f i) := by
  have match_at (i : IX k) : ∃ j : IX m, left t i = left u j ∧ t.val i = u.val j := by
    obtain ⟨r, hr, hs⟩ := exists_rat_btwn (lt_add_of_pos_right (left t i) (weight_pos ht i))
    obtain ⟨j, _, e⟩ := h r i ⟨hr, hs⟩
    exact ⟨j, Prod.mk.inj e⟩
  choose f hf using match_at
  refine ⟨f, ?_, fun i => (hf i).2⟩
  intro i j hij
  apply (left_strict hu).lt_iff_lt.mp
  rw [← (hf i).1, ← (hf j).1]
  exact left_strict ht hij

theorem align_weights {k m : ℕ} {t : S k} {u : S m} (ht : ¬ Rim t) (hu : ¬ Rim u)
    (h : ∀ r : ℚ, ∀ i : IX k, At t r i → ∃ j : IX m,
      At u r j ∧ (left t i, t.val i) = (left u j, u.val j))
    (g : ∀ r : ℚ, ∀ j : IX m, At u r j → ∃ i : IX k,
      At t r i ∧ (left u j, u.val j) = (left t i, t.val i)) :
    (Sigma.mk k t : Σ n, S n) = Sigma.mk m u := by
  obtain ⟨f, hf, hw⟩ := match_intervals ht hu h
  obtain ⟨f', hf', _⟩ := match_intervals hu ht g
  have hkm := Fintype.card_le_of_injective f hf.injective
  have hmk := Fintype.card_le_of_injective f' hf'.injective
  simp only [IX, Fintype.card_fin] at hkm hmk
  have eq : k = m := by omega
  subst m
  apply congrArg (fun v : S k => (Sigma.mk k v : Σ n, S n))
  apply Subtype.ext
  funext i
  have hi : f i = i := le_antisymm (hf.le_id i) (hf.id_le i)
  exact (hw i).trans (congrArg u.val hi)

end HTNegative.Reverse
