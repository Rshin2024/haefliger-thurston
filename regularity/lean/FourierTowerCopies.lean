import FourierTowerLevels
/-!
# Counting replicated slots and preserving the common rapid witness

One integer level covers elapsed time, the actual width and the
frequency cutoff. Replication by a polynomial in these quantities
preserves both properness and the exponential per-row count.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Assembly.Rates
open scoped Topology ContDiff
variable {J : Type} {p : Bootstrap.Parameters} {f : Family J p}

lemma expense_nn (f : Family J p) (q : Row J) : 0 ≤ expense f q :=
  (log_nonneg (by linarith [f.pos q])).trans (expense_log f q)

lemma finite_limit [Finite J] {u : Row J → ℝ}
    (h : ∀ ν, Tendsto (fun i => u (ν,i)) atTop (𝓝 0)) : Tendsto u cofinite (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact eventually_pairs (fun ν => (tendsto_order.mp (h ν)).1 a ha)
      (eventually_cofinite.mpr (Set.toFinite _))
  · intro a ha
    exact eventually_pairs (fun ν => (tendsto_order.mp (h ν)).2 a ha)
      (eventually_cofinite.mpr (Set.toFinite _))

theorem levels_finite [Finite J] (f : Family J p) (h : 4 < p.κ) : Nonempty (Levels f) := by
  have he (ν) : 1 ≤ (f.X ν).T 0 := by linarith [(f.X ν).large]
  have x (ν) := (f.X ν).level_ratios 1 (f.localStep ν) zero_lt_one (he ν) h
  have y (ν) := (f.X ν).levels_small 1 (f.localStep ν) zero_lt_one (he ν) h
  refine ⟨⟨fun q => (f.X q.1).level 1 q.2,fun q => (f.X q.1).level_pos 1 zero_lt_one _,
    fun q => (x q.1 q.2).1,fun q => (x q.1 q.2).2,finite_limit (fun ν => (y ν).1),?_⟩⟩
  apply finite_limit;intro ν
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (y ν).2
    (fun i => div_nonneg (expense_nn f (ν,i)) (Nat.cast_nonneg _))
    (fun i => div_le_div_of_nonneg_right ((f.X ν).log_expense i) (Nat.cast_nonneg _))

namespace Levels
variable (d : Levels f)

lemma slack : ∃ C : ℝ, 0≤C ∧ ∀ q, expense f q ≤ d.weight.val q+C := by
  obtain ⟨C,hC⟩ := ((eventually_cofinite.mp d.dominates.eventually_le).image (expense f)).exists_le
  refine ⟨max 0 C,le_max_left _ _,fun q => ?_⟩
  by_cases e : expense f q ≤ d.weight.val q
  · exact e.trans (le_add_of_nonneg_right (le_max_left _ _))
  · exact ((hC _ ⟨q,e,rfl⟩).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_left (d.weight.positive _).le)

theorem growth : Growth Prod.fst d.weight.val := by
  obtain ⟨C,hC,e⟩ := d.slack
  refine ⟨exp C+1,1,by positivity,zero_le_one,?_⟩
  intro U ν t ht hu
  have h (q : Row J) (hq : q ∈ U) : (q.2:ℝ) ≤ exp (t+C) := by
    have a := ((expense_log f q).trans (e q)).trans (add_le_add_left (hu q hq).2 C)
    have b := (log_le_iff_le_exp (by linarith [f.pos q] : 0 < 2+f.T q)).mp a
    have c := f.clock.index_bound q
    rw [←f.time] at c
    linarith
  have hb : U.card ≤ ⌊exp (t+C)⌋₊+1 := by
    rw [←Finset.card_range (⌊exp (t+C)⌋₊+1)]
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro q hq
      rw [Finset.mem_coe,Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_floor (h q hq))
    · intro x hx y hy eq
      exact Prod.ext ((hu _ hx).1.trans (hu _ hy).1.symm) eq
  have he : (U.card:ℝ) ≤ (⌊exp (t+C)⌋₊:ℝ)+1 := by exact_mod_cast hb
  apply he.trans
  apply (add_le_add_left (Nat.floor_le (exp_pos _).le) 1).trans
  rw [one_mul,exp_add]
  linarith [one_le_exp_iff.mpr ht]

theorem cost (A : ℝ) (ha : 0≤A) {b : Row J → ℝ}
    (h : ∀ q, b q ≤ exp (A*expense f q)) :
    Cost d.weight.val b := by
  obtain ⟨C,_,hC⟩ := d.slack
  refine ⟨exp (A*C),A,(exp_pos _).le,ha,fun q => ?_⟩
  rw [←exp_add]
  exact (h _).trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hC q) ha]))

theorem copies {b : Row J → ℕ} (h : Cost d.weight.val (fun q => (b q:ℝ))) :
    Growth (Prod.fst ∘ Copies.source (N:=b)) (d.weight.val ∘ Copies.source) ∧
    Assembly.Rates.Proper (d.weight.val ∘ Copies.source (N:=b)) :=
  ⟨Copies.growth d.growth (fun q => (d.positive q).le) h,Copies.proper d.proper⟩

end Levels
end HaefligerThurston.Fourier.Tower
