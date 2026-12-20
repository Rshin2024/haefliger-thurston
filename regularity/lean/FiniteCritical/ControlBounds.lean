import FiniteCritical.Control
import FiniteCritical.RapidCompact
import FiniteCritical.WordBounds
import FiniteCritical.WordFixed

/-! # Finite-length signed products and smooth actors in the jet norm -/
noncomputable section
namespace Critical

open Equiv Metric
open FiniteOrderTools.Rapid
open scoped ContDiff commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r m : ℕ} {R R' a b : ℝ} {f g : Perm E}

lemma Small.one (r : ℕ) (R : ℝ) : Small r R 0 (1 : Perm E) :=
  ⟨Shift.Supported.one _,contDiff_id,contDiff_id,Size.one r⟩

lemma Actor.one (R : ℝ) : Actor R (1 : Perm E) :=
  ⟨Shift.Supported.one _,contDiff_id,contDiff_id⟩

def Actor.diff (h : Actor R f) : Diff E :=
  ⟨f,h.regular,h.back,R,fun x hx => h.supp x (by simpa [mem_closedBall] using hx)⟩

lemma Actor.conj_bound [ProperSpace E] (r : ℕ) (h : Actor R g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, a ≤ 1 → ∀ f : Perm E, Small r R a f →
        Small r R (C*a) (g*f*g⁻¹) := by
  obtain ⟨A,_,ka⟩ := bounded_action h.diff r
  obtain ⟨B,kb⟩ := bounded h.inv.diff r
  refine ⟨max 1 (Calculus.conjCost r A B),le_max_left _ _,?_⟩
  intro a hu f hf
  have u := Calculus.conjugation_size (n:=r)
    (g:=(g:E→E)) (v:=(g.symm:E→E)) (u:=((f:E→E)-id))
    (h.regular.of_le (by simp)) (h.back.of_le (by simp))
    (hf.regular.sub contDiff_id) g.apply_symm_apply ka kb hf.size hu
  rw [add_sub_cancel] at u
  refine ⟨(h.supp.mul hf.supp).mul h.supp.inv,
    ((h.regular.of_le (by simp)).comp hf.regular).comp (h.back.of_le (by simp)),
    (h.regular.of_le (by simp)).comp (hf.back.comp (h.back.of_le (by simp))),?_⟩
  exact Calculus.size_mono u le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg)

lemma Actor.list_bound [ProperSpace E] (r : ℕ) (as : List (Perm E))
    (h : ∀ g ∈ as, Actor R g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g ∈ as, ∀ a : ℝ, a ≤ 1 → ∀ f : Perm E, Small r R a f →
        Small r R (C*a) (g*f*g⁻¹) := by
  induction as with
  | nil => exact ⟨1,le_rfl,fun _ he => by simp at he⟩
  | cons g as ih =>
    obtain ⟨C,hc,k⟩ := (h g List.mem_cons_self).conj_bound r
    obtain ⟨B,hb,l⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    refine ⟨max C B,hc.trans (le_max_left ..),?_⟩
    intro z hz a ha f hf
    rcases List.mem_cons.mp hz with rfl | hrest
    · exact (k a ha f hf).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) hf.nonneg)
    · exact (l z hrest a ha f hf).mono le_rfl
        (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg)

/-- A single constant for products of m letters from a symmetric list. -/
def letterCost (r : ℕ) := 2 * Calculus.cost r * (1 + Calculus.cost r)

lemma letter_ge (r : ℕ) : 2 * Calculus.cost r ≤ letterCost r := by
  have h := Calculus.cost_nonneg r
  exact le_mul_of_one_le_right (by positivity) (by linarith)

lemma letter_one (r : ℕ) : 1 ≤ letterCost r :=
  le_trans (by linarith [Calculus.cost_ge r]) (letter_ge r)

lemma letter_pos (r : ℕ) : 0 < letterCost r := zero_lt_one.trans_le (letter_one r)

lemma small_list {l : List (Perm E)} (ha : 0 ≤ a) (hs : 2 * Calculus.cost r * a ≤ 1)
    (hl : (l.length : ℝ) * letterCost r * a ≤ 1)
    (hb : ∀ f ∈ l, Small r R a f ∨ Small r R a f⁻¹) :
    Small r R ((l.length : ℝ) * letterCost r * a) l.prod := by
  induction l with
  | nil =>
    simpa only [List.length_nil,List.prod_nil,Nat.cast_zero,zero_mul] using Small.one (E:=E) r R
  | cons f l ih =>
    rw [List.length_cons,Nat.cast_succ] at hl ⊢
    have hp := letter_pos r
    have le : (l.length : ℝ) * letterCost r * a ≤ 1 :=
      le_trans (by gcongr; linarith) hl
    have smallHead : Small r R (2 * Calculus.cost r * a) f := by
      rcases hb _ List.mem_cons_self with h | h
      · exact h.mono le_rfl (le_mul_of_one_le_left ha (by linarith [Calculus.cost_ge r]))
      · simpa only [inv_inv] using h.inv hs
    have tail := ih le (fun g hg => hb g (List.mem_cons_of_mem _ hg))
    rw [List.prod_cons]
    apply (smallHead.mul tail le).mono le_rfl
    have hk := Calculus.cost_nonneg r
    calc
      _ ≤ (l.length : ℝ) * letterCost r * a + 2 * Calculus.cost r * a *
            (1 + Calculus.cost r * 1) := by gcongr
      _ = _ := by unfold letterCost; ring

lemma small_short (ha : 0 ≤ a) (hs : ((m : ℝ) + 1) * letterCost r * a ≤ 1)
    (hw : Word.Short (Small r R a) m f) :
    Small r R (((m : ℝ) + 1) * letterCost r * a) f := by
  obtain ⟨l,hl,hb,rfl⟩ := hw
  have k := letter_pos r
  have hlen : (l.length : ℝ) * letterCost r * a ≤ ((m : ℝ) + 1) * letterCost r * a := by
    gcongr
    exact le_trans (by exact_mod_cast hl : (l.length:ℝ) ≤ m) (by linarith)
  have he : 2 * Calculus.cost r * a ≤ 1 := by
    apply le_trans _ hs
    apply mul_le_mul_of_nonneg_right _ ha
    exact (letter_ge r).trans (le_mul_of_one_le_left k.le (by simp))
  exact (small_list ha he (hlen.trans hs) hb).mono le_rfl hlen

end Critical

