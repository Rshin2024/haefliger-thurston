import ThinInternalPlaced

/-!
# Diagonal improvement of a countable list of rapid bounds

The original proper weight need not be integer valued, nor must the
indices be arranged in a particular order. A level is chosen after
examining the bounds up to that level in the single slot.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Real Set Metric Assembly
open scoped ContDiff

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Weight I}
  {A : I → ℝ} {u : I → E → F}

lemma improve_weight {c : ℕ → I → ℝ} (h : ∀ n, Rates.Rapid a.val (c n)) :
    ∃ w : Witness a, ∀ n, Rates.Rapid w.val (c n) := by
  classical
  let Q := fun i (k : ℕ) => ∀ n ≤ k, c n i ≤ exp (-((k:ℝ)^2)*a.val i)
  have hq (k : ℕ) : ∀ᶠ i in cofinite, Q i k := by
    apply (eventually_all_finite (Set.finite_Iic k)).mpr
    intro n _
    have hn : Rates.Rapid a.val (fun i => exp ((k:ℝ)^2 * a.val i) * c n i) :=
      (h n).cost (K:=1) (d:=(k:ℝ)^2) zero_le_one (sq_nonneg _) (fun _ => by simp)
    filter_upwards [rate_little a.proper.diverge hn zero_lt_one] with i hi
    rw [neg_mul,exp_neg,← one_div]
    exact (le_div_iff₀' (exp_pos _)).mpr hi
  let f (i : I) := Nat.findGreatest (Q i) ⌊a.val i⌋₊
  have hf : Tendsto f cofinite atTop := by
    apply Filter.tendsto_atTop.mpr
    intro n
    filter_upwards [hq n,a.proper.diverge.eventually (eventually_ge_atTop (n:ℝ))] with i hi hn
    exact Nat.le_findGreatest (Nat.le_floor hn) hi
  have he : ∀ᶠ i in cofinite, Q i (f i) := by
    filter_upwards [hq 0] with i hi
    exact Nat.findGreatest_spec (Nat.zero_le _) hi
  have ht : Tendsto (fun i => (f i:ℝ)) cofinite atTop := tendsto_natCast_atTop_atTop.comp hf
  let w : Witness a := {
    val i := (f i:ℝ) * a.val i
    nonneg i := mul_nonneg (Nat.cast_nonneg _) (a.positive i).le
    faster M _ := (ht.eventually (eventually_ge_atTop M)).mono
      (fun i hi => mul_le_mul_of_nonneg_right hi (a.positive i).le) }
  refine ⟨w,?_⟩
  intro n M _
  apply Rates.eventual zero_le_one
  filter_upwards [he,hf.eventually (eventually_ge_atTop n),ht.eventually (eventually_ge_atTop M)]
    with i hi hn hM
  apply (hi n hn).trans
  rw [one_mul,exp_le_exp]
  change -((f i:ℝ)^2) * a.val i ≤ -M*((f i:ℝ)*a.val i)
  rw [← mul_assoc,neg_mul M,sq]
  exact mul_le_mul_of_nonneg_right (neg_le_neg
    (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _))) (a.positive i).le

structure LocalRapid (A : I → ℝ) (u : I → E → F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  bounds : ∀ R : ℝ, 0 ≤ R → ∀ n, ∃ c : I → ℝ, Rates.Rapid A c ∧
    ∀ i, ∀ x ∈ closedBall 0 R, At (u i) n x (c i)

namespace LocalRapid

lemma improve (h : LocalRapid a.val u) : ∃ w : Witness a, LocalRapid w.val u := by
  choose c hc he using fun k : ℕ => h.bounds k (Nat.cast_nonneg _) k
  obtain ⟨w,hw⟩ := improve_weight hc
  refine ⟨w,h.smooth,?_⟩
  intro R _ n
  obtain ⟨k,hk⟩ := exists_nat_ge (max R (n:ℝ))
  have hn : n ≤ k := Nat.cast_le.mp ((le_max_right ..).trans hk)
  exact ⟨_,hw k,fun i _ hx =>
    (he k i _ (closedBall_subset_closedBall ((le_max_left ..).trans hk) hx)).mono hn le_rfl⟩

lemma relax {B : I → ℝ} (h : LocalRapid A u) (e : ∀ᶠ i in cofinite, B i ≤ A i) :
    LocalRapid B u := by
  refine ⟨h.smooth,?_⟩
  intro R hr n
  obtain ⟨c,hc,he⟩ := h.bounds R hr n
  exact ⟨_,hc.relax e,he⟩

lemma jets (h : LocalRapid A u) (ha : ∀ i, 0 ≤ A i) {R : ℝ} (hr : 0 ≤ R) :
    Jets A (fun _ => closedBall (0:E) R) u := by
  refine ⟨h.smooth,?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.bounds R hr (n+1)
  exact ⟨c,Moderate.of_rate ha hc (fun i =>
    (he i 0 (mem_closedBall_self hr)).nonneg),fun i _ hx k hk =>
      he i _ hx _ (Nat.succ_le_succ hk)⟩

lemma small (h : LocalRapid A u) (ha : Tendsto A cofinite atTop) {R : ℝ} (hr : 0 ≤ R) :
    ∀ᶠ i in cofinite, ∀ x ∈ closedBall 0 R, ‖u i x‖ ≤ exp (-A i) := by
  obtain ⟨c,hc,he⟩ := h.bounds R hr 0
  have hh : Rates.Rapid A (fun i => exp (A i) * c i) :=
    hc.cost (K:=1) (d:=1) zero_le_one zero_le_one (fun _ => by simp)
  filter_upwards [rate_little ha hh zero_lt_one] with i hi
  intro x hx
  apply (he i _ hx).value.trans
  rw [exp_neg,← one_div]
  exact (le_div_iff₀' (exp_pos _)).mpr hi

end LocalRapid
end HaefligerThurston.ThinArray.Internal
