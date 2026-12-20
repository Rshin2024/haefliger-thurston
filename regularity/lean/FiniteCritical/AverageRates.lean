import FiniteCritical.AverageInterpolation

/-!
The choice of b and m and the independent small-input bounds. Even the
price of the ratio word may be fixed independently of b and m.
-/
noncomputable section
namespace Critical.Average
open MeasureTheory

def incrementScale (r m : ℕ) (A ε : ℝ) := growth r * (A * ε) / m

def finalCost (r : ℕ) (A : ℝ) := growth r * (actorCost r * (growth r * A))

def ratioCost (r : ℕ) (A : ℝ) := 4 * letterCost r * (actorCost r * (growth r * A))

variable {r m : ℕ} {A ε δ : ℝ}

theorem finalCost_ge (r : ℕ) (hA : 1 ≤ A) : 1 ≤ finalCost r A :=
  one_le_mul_of_one_le_of_one_le (growth_ge r) (one_le_mul_of_one_le_of_one_le
    (actorCost_ge r) (one_le_mul_of_one_le_of_one_le (growth_ge r) hA))

theorem ratioCost_ge (r : ℕ) (hA : 1 ≤ A) : 1 ≤ ratioCost r A :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (letter_one r))
    (one_le_mul_of_one_le_of_one_le
      (actorCost_ge r) (one_le_mul_of_one_le_of_one_le (growth_ge r) hA))

theorem scale_nonneg (r m : ℕ) (hA : 1 ≤ A) (he : 0 ≤ ε) :
    0 ≤ incrementScale r m A ε :=
  div_nonneg (mul_nonneg (zero_le_one.trans (growth_ge r))
    (mul_nonneg (zero_le_one.trans hA) he)) (Nat.cast_nonneg _)

theorem scale_prod (r : ℕ) (hm : 0 < m) (A ε : ℝ) :
    (m:ℝ) * growth r * (actorCost r * incrementScale r m A ε) = finalCost r A * ε := by
  have hp : 0 < (m : ℝ) := by positivity
  unfold incrementScale finalCost
  field_simp

theorem ratio_le (r : ℕ) (hm : 0 < m) (hA : 1 ≤ A) (he : 0 ≤ ε) :
    (((m+2:ℕ):ℝ)+1) * letterCost r * (actorCost r * incrementScale r m A ε)
      ≤ ratioCost r A * ε := by
  have hp : 0 < (m : ℝ) := by positivity
  have hM : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl : (((m+2:ℕ):ℝ)+1) ≤ 4 * (m:ℝ) := by push_cast; linarith
  have hh := zero_le_one.trans (actorCost_ge r)
  have hi := scale_nonneg r m hA he
  calc
    _ ≤ 4 * (m:ℝ) * letterCost r * (actorCost r * incrementScale r m A ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (letter_pos r).le)
        (mul_nonneg hh hi)
    _ = _ := by unfold incrementScale ratioCost; field_simp

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Choose a single smallness threshold before knowing the number of increments. -/
theorem threshold (r : ℕ) (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ m : ℕ, 0 < m →
      2 * Calculus.cost r * (A*ε) ≤ 1 ∧
      incrementScale r m A ε ≤ 1 ∧
      (m:ℝ) * growth r * (actorCost r * incrementScale r m A ε) ≤ 1 ∧
      Calculus.detCost E * ((m:ℝ) * growth r * (actorCost r * incrementScale r m A ε)) ≤ 1/2 ∧
      ratioCost r A * ε ≤ 1 := by
  have hp := zero_lt_one.trans_le hA
  have hq := zero_lt_one.trans_le (Calculus.cost_ge r)
  have hd := zero_lt_one.trans_le (Calculus.detCost_ge E)
  have hf := zero_lt_one.trans_le (finalCost_ge r hA)
  have hw := zero_lt_one.trans_le (ratioCost_ge r hA)
  let c := min (1 / (2 * Calculus.cost r * A))
    (min ((1/2) / (Calculus.detCost E * finalCost r A)) (1 / ratioCost r A))
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro ε he hc m hm
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hdet : Calculus.detCost E * (finalCost r A * ε) ≤ 1/2 := by
    rw [← mul_assoc, mul_comm _ ε]
    exact (le_div_iff₀ (by positivity)).mp h₃
  have hfin : finalCost r A * ε ≤ 1 := by
    have h := le_mul_of_one_le_left (mul_nonneg hf.le he) (Calculus.detCost_ge E)
    linarith
  rw [scale_prod r hm]
  refine ⟨?_,?_,hfin,hdet,?_⟩
  · rw [← mul_assoc, mul_comm _ ε]
    exact (le_div_iff₀ (by positivity)).mp h₁
  · have hg := zero_lt_one.trans_le (growth_ge r)
    have ht := zero_lt_one.trans_le (actorCost_ge r)
    have hi : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    calc
      _ ≤ growth r * (A*ε) := div_le_self (by positivity) hi
      _ = growth r * A * ε := (mul_assoc _ _ _).symm
      _ ≤ finalCost r A * ε := by
        refine mul_le_mul_of_nonneg_right ?_ he
        exact (le_mul_of_one_le_left (by positivity) (actorCost_ge r)).trans
          (le_mul_of_one_le_left (by positivity) (growth_ge r))
      _ ≤ _ := hfin
  · rw [mul_comm]
    exact (le_div_iff₀ hw).mp h₄


/-- Separate the deterministic drift and the square root cost. -/
theorem choose_rate {L M : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ (b : ℝ) (m : ℕ), 0 < b ∧ b ≤ 1/32 ∧ 0 < m ∧
      ∀ ε : ℝ, 0 ≤ ε →
        Real.sqrt m * (L * ε / m) + (m:ℝ) * (M * b * ε / m) ≤ δ * ε := by
  let b := min (1/32) (δ/2/(M+1))
  have hb : 0 < b := by unfold b; positivity
  have hbM : M*b ≤ δ/2 := by
    calc
      _ ≤ (M+1)*b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ ≤ (M+1)*(δ/2/(M+1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((L / (δ/2))^2)
  have hp : 0 < (m:ℝ) := lt_of_le_of_lt (sq_nonneg _) hm
  have hs : L / (δ/2) ≤ Real.sqrt m :=
    le_of_sq_le_sq (hm.le.trans (Real.sq_sqrt hp.le).symm.le) (Real.sqrt_nonneg _)
  have ht : Real.sqrt m * L ≤ (m : ℝ) * (δ/2) := by
    calc
      _ ≤ Real.sqrt m * (Real.sqrt m * (δ/2)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hs) (Real.sqrt_nonneg _)
      _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt hp.le]
  refine ⟨b,m,hb,min_le_left _ _,by exact_mod_cast hp,?_⟩
  intro ε he
  calc
    _ = (Real.sqrt m * L / m) * ε + (M*b)*ε := by field_simp
    _ ≤ (δ/2) * ε + (δ/2) * ε := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ he)
        (mul_le_mul_of_nonneg_right hbM he)
      rw [div_le_iff₀ hp, mul_comm (δ/2)]
      exact ht
    _ = _ := by ring

variable {E} [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem choose_parameters (r : ℕ) (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ (b : ℝ) (m : ℕ), 0 < b ∧ b ≤ 1/32 ∧ 0 < m ∧
      ∀ ε : ℝ, 0 ≤ ε →
        Real.sqrt m * (pullCost E r * (count E r * (volFactor μ *
          (actorCost r * incrementScale r m A ε)))) +
        (m:ℝ) * (pullCost E r * (driftCost μ r * b * incrementScale r m A ε))
          ≤ δ * ε := by
  let L := pullCost E r * (count E r * (volFactor μ * (actorCost r * (growth r * A))))
  let M := pullCost E r * (driftCost μ r * (growth r * A))
  have hp := pullCost_nonneg E r
  have hd := driftCost_nonneg μ r
  have hg := zero_le_one.trans (growth_ge r)
  have ha := zero_le_one.trans hA
  obtain ⟨b,m,hb,hb',hm,h⟩ := choose_rate (L := L) (M := M)
    (by unfold M; positivity) hδ
  refine ⟨b,m,hb,hb',hm,?_⟩
  intro ε he
  exact (le_of_eq (by unfold L M incrementScale; ring)).trans (h ε he)

end Critical.Average
