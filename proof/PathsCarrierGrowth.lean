import PathsCarrierBatch

/-!
# Counting and coordinate comparability at the chosen address weight

All original slots and all of their directed descendants obey one
exponential count bound at a weight strictly slower than the first
compression level. No finite truncation is needed.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Smooth Sheets Filter Real Assembly.Rates
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a : ℕ} {R : Gauge.Rates}

namespace Weight
variable (L : Tower.Levels τ.family)

lemma row_size (q : Row J) : (q.2:ℝ)+1 ≤ (val L q)^2 := by
  have e (j : J) (i : ℕ) : i+1 ≤ L.ρ (j,i) := by
    induction i with
    | zero => exact L.pos _
    | succ i ih =>
      have u : (L.ρ (j,i):ℝ) < L.ρ (j,i+1) :=
        lt_of_lt_of_le (lt_mul_of_one_lt_left (L.positive _) (by linarith [growth Q] : 1<b.κ/4))
          (L.lower (j,i))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Nat.cast_lt.mp u))
  apply le_trans _ (square L (growth Q) q)
  change _ ≤ (L.ρ q:ℝ)
  exact_mod_cast e q.1 q.2

theorem counts : Growth Prod.fst (val L) := by
  refine ⟨1,2,zero_le_one,by norm_num,?_⟩
  intro s j t ht e
  have injection : Set.InjOn Prod.snd (s:Set (Row J)) := by
    intro u hu v hv b
    exact Prod.ext ((e _ hu).1.trans (e _ hv).1.symm) b
  have include' : s.image Prod.snd ⊆ Finset.range ⌊t^2⌋₊ := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    apply Nat.le_floor
    push_cast
    exact (row_size L q).trans (pow_le_pow_left₀
      (zero_le_one.trans (one L (growth Q) q)) (e _ hq).2 _)
  have z := Finset.card_le_card include'
  rw [Finset.card_image_of_injOn injection,Finset.card_range] at z
  calc
    _ ≤ (⌊t^2⌋₊:ℝ) := Nat.cast_le.mpr z
    _ ≤ t^2 := Nat.floor_le (sq_nonneg _)
    _ ≤ 1*exp (2*t) := by
      rw [one_mul,two_mul,exp_add,sq]
      exact mul_self_le_mul_self ht ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp t))

lemma shift (j : J) (i k : ℕ) :
    val L (j,i+k) ≤ factor b^k * val L (j,i) := by
  induction k with
  | zero => rw [pow_zero,one_mul,Nat.add_zero]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (adjacent L (growth Q) (j,i+k)).trans
      (mul_le_mul_of_nonneg_left ih (factor_pos (growth Q)).le)

lemma relate {j : J} {i k c : ℕ} (h : k ≤ i+c) :
    val L (j,k) ≤ factor b^c * val L (j,i) :=
  (monotone L (growth Q) j h).trans (shift L _ _ _)

end Weight

namespace Batch
variable (B : Batch τ L t R m a I)

theorem counts : Growth (fun u : B.Station => B.outer u.1) B.packet.weight.val := by
  obtain ⟨C,D,c,d,h⟩ := Run.expense_price τ L m a
  refine (Weight.counts L).copies B.coord B.packet.weight.val (fun _ => le_rfl) c d ?_
  intro s q t _ e
  have z := B.fiber_bound s q (fun u hu => (e u hu).1)
  rcases s.eq_empty_or_nonempty with rfl|x
  · simp only [Finset.card_empty,Nat.cast_zero];positivity
  obtain ⟨u,hu⟩ := x
  have w : Weight.val L q ≤ t := by rw [← (e u hu).1];exact (e u hu).2
  exact (Nat.cast_le.mpr z).trans ((h q).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left w d)) c))

theorem outer_counts : Growth (fun u : B.Station => u.1) B.packet.weight.val := by
  obtain ⟨C,D,c,d,h⟩ := B.counts
  refine ⟨C,D,c,d,fun s i t ht e => h s (B.outer i) t ht ?_⟩
  exact fun u hu => ⟨congrArg _ (e u hu).1,(e u hu).2⟩

end Batch
end HaefligerThurston.Paths
