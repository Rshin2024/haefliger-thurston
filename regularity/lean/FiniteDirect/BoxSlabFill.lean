import FiniteDirect.Order
import FiniteDirect.BoxSlabGaps

/-!
# Descent across one free coordinate

When exactly one level is marked, both pieces have a free end.
Any number of additional levels only introduces pieces fixed at
both ends. These use the induction hypothesis one degree lower.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

namespace Slab
variable (D : Slab n) {a b t : ℝ} {L H : Prop} {C : Finset ℝ} {x : E n}


def FreeEnds (D : Slab n) : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ L H : Prop, (L ∧ ¬ H) ∨ (¬ L ∧ H) →
    ∀ N, Acyclic (obj (D.region a b L H ∅)) N

def BothEnds (D : Slab n) (N : ℕ) : Prop :=
  ∀ a b : ℝ, a < b → Acyclic (obj (D.region a b True True ∅)) N

omit [FiniteDirect.Regularity] in
lemma lower_small (h : t ∈ C) : lower t C ⊂ C :=
  ⟨fun _ e => (in_lower.mp e).1,fun e => (lt_irrefl t) (in_lower.mp (e h)).2⟩

omit [FiniteDirect.Regularity] in
lemma upper_small (h : t ∈ C) : upper t C ⊂ C :=
  ⟨fun _ e => (in_upper.mp e).1,fun e => (lt_irrefl t) (in_upper.mp (e h)).2⟩

omit [FiniteDirect.Regularity] in
lemma lower_in (h : (C : Set ℝ) ⊆ Set.Ioo a b) :
    (lower t C : Set ℝ) ⊆ Set.Ioo a t := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := in_lower.mp hx
  exact ⟨(h h₁).1,h₂⟩

omit [FiniteDirect.Regularity] in
lemma upper_in (h : (C : Set ℝ) ⊆ Set.Ioo a b) :
    (upper t C : Set ℝ) ⊆ Set.Ioo t b := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := in_upper.mp hx
  exact ⟨h₂,(h h₁).2⟩

variable {N : ℕ}

lemma many (f : D.FreeEnds) (g : D.BothEnds N) (hab : a < b)
    (h : (C : Set ℝ) ⊆ Set.Ioo a b) (active : C.Nonempty ∨ L ∨ H) :
    Acyclic (obj (D.region a b L H C)) N := by
  classical
  induction C using Finset.strongInductionOn generalizing a b L H with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with he|hc
    · subst C
      have lh : L ∨ H := active.resolve_left (by simp)
      by_cases hl : L
      · by_cases hh : H
        · rw [eq_true hl,eq_true hh]
          exact g a b hab
        · exact f hab L H (.inl ⟨hl,hh⟩) N
      · exact f hab L H (.inr ⟨hl,lh.resolve_left hl⟩) N
    obtain ⟨t,ht⟩ := hc
    have hx := h ht
    exact (D.divide L H ht hx.1 hx.2).fill
      (ih _ (lower_small ht) hx.1 (lower_in h) (.inr (.inr trivial)))
      (ih _ (upper_small ht) hx.2 (upper_in h) (.inr (.inl trivial)))

lemma one_cut (f : D.FreeEnds) (ha : a < t) (hb : t < b) (N : ℕ) :
    Acyclic (obj (D.marked a b {t})) N := by
  apply (D.divide False False (Finset.mem_singleton_self t) ha hb).fill
  · have hl : lower t {t} = ∅ := by ext z; simp [in_lower]; rintro rfl; exact le_rfl
    rw [hl]
    exact f ha _ _ (.inr ⟨id,trivial⟩) N
  · have hh : upper t {t} = ∅ := by ext z; simp [in_upper]; rintro rfl; exact le_rfl
    rw [hh]
    exact f hb _ _ (.inl ⟨trivial,id⟩) N

theorem step (f : D.FreeEnds) (g : D.BothEnds (N-1)) (hab : a < b) :
    Acyclic (obj (D.plain a b)) N := by
  apply gap_step (R:=D.plain a b) (D.compact a b) (fun _ hx => hx.1) D.r hab
  intro T hT h
  apply D.common_fills
  split
  next he =>
    obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp he
    have ht := hT (Finset.mem_singleton_self _)
    exact D.one_cut f ht.1 ht.2 N
  next =>
    exact D.many f g hab hT (.inl h)

end Slab

end FiniteTransport.Box
