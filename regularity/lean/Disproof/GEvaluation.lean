import Disproof.GClipAdd
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Oriented interval evaluation modulo marked boundaries -/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip FiniteTransport.Box

private lemma three_levels {A : Type} [AddCommGroup A] (F : ℝ → ℝ → A)
    (P : ℝ → Prop) (diag : ∀ a, F a a = 0) (rev : ∀ a b, F a b = -F b a)
    (ordered : ∀ a b c, P a → P b → P c → a < b → b < c → F a c = F a b + F b c)
    {a b c : ℝ} (ha : P a) (hb : P b) (hc : P c) : F a c = F a b + F b c := by
  rcases lt_trichotomy a b with hab|rfl|hba
  · rcases lt_trichotomy b c with hbc|rfl|hcb
    · exact ordered a b c ha hb hc hab hbc
    · rw [diag, add_zero]
    rcases lt_trichotomy a c with hac|rfl|hca
    · rw [ordered a c b ha hc hb hac hcb, rev b c]
      abel
    · rw [diag, rev b a, add_neg_cancel]
    · rw [rev a c, rev b c, ordered c a b hc ha hb hca hab]
      abel
  · rw [diag, zero_add]
  · rcases lt_trichotomy b c with hbc|rfl|hcb
    · rcases lt_trichotomy a c with hac|rfl|hca
      · rw [rev a b, ordered b a c hb ha hc hba hac]
        abel
      · rw [diag, rev b a, add_neg_cancel]
      · rw [rev a b, rev a c, ordered b c a hb hc ha hbc hca]
        abel
    · rw [diag,add_zero]
    · rw [rev a b, rev a c, rev b c, ordered c b a hc hb ha hcb hba]
      abel

abbrev Target (Y : Obj) (m : ℕ) := Y.Ch (m+1) ⧸ LinearMap.range (Y.d (m+1))

abbrev quotient (Y : Obj) (m : ℕ) : Y.Ch (m+1) →ₗ[ℤ] Target Y m :=
  (LinearMap.range (Y.d (m+1))).mkQ

lemma quotient_zero {Y : Obj} {m : ℕ} {z : Y.Ch (m+1)} :
    quotient Y m z = 0 ↔ ∃ w : Y.Ch (m+2), Y.d (m+1) w = z :=
  Submodule.Quotient.mk_eq_zero _

variable [FiniteDirect.Regularity] {n m : ℕ} (D : Slab n) {l u a b c : ℝ}

def value (l u : ℝ) (m : ℕ) (a b : ℝ) :
    (obj (D.plain l u)).Ch (m+1) →ₗ[ℤ] Target (obj (D.region l u True True ∅)) m :=
  let Q := quotient (obj (D.region l u True True ∅)) m
  if a < b then Q.comp (clip D l u a b (m+1)) else
  if b < a then -(Q.comp (clip D l u b a (m+1))) else 0

lemma value_pos (hab : a < b) (z : (obj (D.plain l u)).Ch (m+1)) :
    value D l u m a b z =
      quotient (obj (D.region l u True True ∅)) m (clip D l u a b (m+1) z) := by
  simp only [value,ite_eq_left hab,LinearMap.comp_apply]

lemma value_swap (a b : ℝ) (z : (obj (D.plain l u)).Ch (m+1)) :
    value D l u m a b z = -value D l u m b a z := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp [value,h,h.not_gt]
  · simp [value]
  · simp [value,h,h.not_gt]

theorem value_add (low : D.BothEnds m)
    (ai : a ∈ Set.Ioo l u) (bi : b ∈ Set.Ioo l u) (ci : c ∈ Set.Ioo l u)
    (z : (obj (D.plain l u)).Ch (m+1))
    (ha : (gap (D.plain l u) D.r a).Support z)
    (hb : (gap (D.plain l u) D.r b).Support z)
    (hc : (gap (D.plain l u) D.r c).Support z)
    (hz : (obj (D.plain l u)).d m z = 0) :
    value D l u m a c z = value D l u m a b z + value D l u m b c z := by
  refine three_levels (fun x y => value D l u m x y z)
    (fun t => t ∈ Set.Ioo l u ∧ (gap (D.plain l u) D.r t).Support z)
    (fun x => by simp [value]) (fun x y => value_swap D x y z)
    ?_ ⟨ai,ha⟩ ⟨bi,hb⟩ ⟨ci,hc⟩
  intro x y t hx hy ht hxy hyt
  have e := quotient_zero.mpr (clip_add D low hx.1.1 hxy hyt ht.1.2 z hx.2 hy.2 ht.2 hz)
  rw [map_sub, map_sub] at e
  rw [value_pos D (hxy.trans hyt), value_pos D hxy, value_pos D hyt]
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp e)).trans (add_comm _ _)

theorem value_kill (ai : a ∈ Set.Ioo l u) (bi : b ∈ Set.Ioo l u)
    (z : (obj (D.plain l u)).Ch (m+2))
    (ha : (gap (D.plain l u) D.r a).Support z)
    (hb : (gap (D.plain l u) D.r b).Support z) :
    value D l u m a b ((obj (D.plain l u)).d (m+1) z) = 0 := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [value_pos D h]
    exact quotient_zero.mpr ⟨_,clip_d D ai.1 h bi.2 z ha hb⟩
  · simp [value]
  · rw [value_swap D a b, value_pos D h, neg_eq_zero]
    exact quotient_zero.mpr ⟨_,clip_d D bi.1 h ai.2 z hb ha⟩

end HTNegative.Reverse
