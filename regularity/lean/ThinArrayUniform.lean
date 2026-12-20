import ThinArrayScaling
import FactorRealTransport

/-!
# Uniform factorizations at arbitrary proper weights

Use the actual finite-dimensional commutator recipe on a fixed ball.
For every fixed word position the output and its inverse decay rapidly
at the same witness as the input. The word length is independent of
the slot, including slots for which the recipe returns the empty word.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Summation Filter Metric Real

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {a : Weight I} {w : Witness a} {x : I → Diff E}
  {b J : ℕ}

structure Uniform (w : Witness a) (x : I → Diff E) : Prop where
  decay : Both w.val x
  supports : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, Inside (x i).val R

omit [ProperSpace E] in
lemma Uniform.radius (h : Uniform w x) : ∃ b : ℕ, ∀ i, Inside (x i).val b := by
  obtain ⟨R,_,he⟩ := h.supports
  obtain ⟨b,hb⟩ := exists_nat_ge R
  exact ⟨b,fun i => (he i).enlarge hb⟩

lemma Uniform.root (h : Uniform w x) (s : ℕ) :
    Assembly.Rates.Rapid w.val (fun i => Rapid.root (x i) s) :=
  rapid_root (gauge_sub.mp h.decay.1 s) (fun _ => gauge_nn _ _) (by decide : 20 ≠ (0:ℕ))

lemma factor_valid (Q : Estimate E b J) (h : Uniform w x) (hb : ∀ i, Inside (x i).val b) :
    ∀ᶠ i in cofinite, val (Q.list (x i)) = x i := by
  have r := h.root Q.s
  filter_upwards [rate_little w.diverge r Q.positive.1,rate_little w.diverge r Q.positive.2.1,
    rate_little w.diverge r zero_lt_one] with i hc hs hu
  by_cases hi : x i = 1
  · rw [Q.empty (fun e => e.2.1 hi),hi]; rfl
  have he : gauge (x i) Q.s ≤ Q.c * root (x i) Q.s ^ 17 := by
    rw [← root_power]
    exact (pow_le_pow_of_le_one (root_nn _ _) hu (by decide : 17+1 ≤ 20)).trans
      (by rw [pow_succ'];exact mul_le_mul_of_nonneg_right hc (pow_nonneg (root_nn _ _) _))
  exact (Q.specification _ ⟨hb i,hi,hs,he⟩).2.1

lemma factor_entries (Q : Estimate E b J) (h : Uniform w x) (k : ℕ) :
    Uniform w (fun i => (entry (Q.list (x i)) k).1) ∧
    Uniform w (fun i => (entry (Q.list (x i)) k).2) := by
  have r := h.root Q.s
  have e (n : ℕ) : ∀ᶠ i in cofinite, (gauge (entry (Q.list (x i)) k).1 n ≤
      Q.C n * root (x i) Q.s ∧ gauge (entry (Q.list (x i)) k).2 n ≤
      (Q.C n * divider (Q.index n)) * root (x i) Q.s) := by
    filter_upwards [rate_little w.diverge r zero_lt_one,
      rate_little w.diverge r (Q.positive.2.2 n).1,
      rate_little w.diverge (gauge_sub.mp h.decay.1 (2*(Q.index n+1))) zero_lt_one] with i a d v
    exact Q.cost k a d v
  constructor
  · refine ⟨Decays.both (gauge_sub.mpr ?_) w.diverge,|Q.outer|,abs_nonneg _,fun i =>
      ((Q.supports (x i) k).1).enlarge (le_abs_self _)⟩
    exact fun n => rate_of_eventual (rate_scale (Q.positive.2.2 n).2.le r)
      ((e n).mono (fun _ v => v.1))
  · refine ⟨Decays.both (gauge_sub.mpr ?_) w.diverge,|Q.outer|,abs_nonneg _,fun i =>
      ((Q.supports (x i) k).2).enlarge (le_abs_self _)⟩
    exact fun n => rate_of_eventual
      (rate_scale (mul_nonneg (Q.positive.2.2 n).2.le (divider_pos _).le) r)
      ((e n).mono (fun _ v => v.2))

end HaefligerThurston.ThinArray
