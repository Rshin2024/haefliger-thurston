import TameSobolev

/-! A product of at most 2^d letters may be grouped into d binary
levels. At each level the fixed low-order smallness condition is
independent of the chosen high order. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid HaefligerThurston.Factor
open MeasureTheory Factor.Coordinates Factor.Concrete Metric

variable {I : Type} [Fintype I] [DecidableEq I] {μ : Measure (Space I)}
    {g h : Diff (Space I)} {r d : ℕ} {a b : ℝ}

def control (μ : Measure (Space I)) (r : ℕ) (a b : ℝ) (g : Diff (Space I)) :=
  inBall g ∧ sob μ (core I) g ≤ a ∧ sob μ r g ≤ b

lemma control.one (ha : 0 ≤ a) (hb : 0 ≤ b) : control μ r a b 1 :=
  ⟨inBall.one,(sob_one μ _).trans_le ha,(sob_one μ _).trans_le hb⟩

lemma control.mono (u : control μ r a b g) {x y : ℝ} (ha : a ≤ x) (hb : b ≤ y) :
    control μ r x y g := ⟨u.1,u.2.1.trans ha,u.2.2.trans hb⟩

variable (c : Calculus μ)
def mult (r d : ℕ) := (2*c.K r)^(d+1)

lemma mult_ge (r d : ℕ) : 1 ≤ mult c r d :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (c.hK _))

lemma mult_nn (r d : ℕ) : 0 ≤ mult c r d := zero_le_one.trans (mult_ge ..)

lemma mult_increasing (r : ℕ) : Monotone (mult c r) := by
  intro i j h
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (c.hK _))
    (Nat.succ_le_succ h)

lemma mult_step (r d : ℕ) (a : ℝ) :
    c.K r * (mult c r d * a + mult c r d * a) = mult c r (d+1) * a := by
  unfold mult
  rw [pow_succ (2*c.K r) (d+1)]
  ring

lemma small {g : Diff (Space I)} (t : control μ r a b g) (ha : c.W * a ≤ 1) :
    c.W * sob μ (core I) g ≤ 1 :=
  (mul_le_mul_of_nonneg_left t.2.1 (zero_le_one.trans c.hW)).trans ha

lemma leaf (hr : core I ≤ r) (t : OrInverse (control μ r a b) g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (k : c.W * a ≤ 1) :
    control μ r (mult c (core I) 0 * a) (mult c r 0 * b) g := by
  rcases t with t|t
  · exact t.mono (le_mul_of_one_le_left ha (mult_ge ..)) (le_mul_of_one_le_left hb (mult_ge ..))
  · have u (j : ℕ) : c.K j ≤ mult c j 0 := by simp only [mult,zero_add,pow_one];linarith [c.hK j]
    have h := small c t k
    rw [←inv_inv g]
    exact ⟨t.1.inv,(inverse_sob c t.1 le_rfl h).trans
        (mul_le_mul (u _) t.2.1 (sob_nn ..) (mult_nn ..)),
      (inverse_sob c t.1 hr h).trans
        (mul_le_mul (u _) t.2.2 (sob_nn ..) (mult_nn ..))⟩

lemma branch (hr : core I ≤ r)
    (k : c.W * (mult c (core I) d * a) ≤ 1)
    (u : control μ r (mult c (core I) d * a) (mult c r d * b) g)
    (v : control μ r (mult c (core I) d * a) (mult c r d * b) h) :
    control μ r (mult c (core I) (d+1) * a) (mult c r (d+1) * b) (g*h) := by
  rw [←mult_step,←mult_step]
  have x := small c u k
  have y := small c v k
  exact ⟨u.1.mul v.1,(mul_sob c u.1 v.1 le_rfl x y).trans
      (mul_le_mul_of_nonneg_left (add_le_add u.2.1 v.2.1) (zero_le_one.trans (c.hK _))),
    (mul_sob c u.1 v.1 hr x y).trans
      (mul_le_mul_of_nonneg_left (add_le_add u.2.2 v.2.2) (zero_le_one.trans (c.hK _)))⟩

end HaefligerThurston.Tame
