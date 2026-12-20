import Peak.AMass

/-! # Energy of the selected representative coefficients -/
noncomputable section
namespace Peak.A
open Filter
open scoped Topology Classical

variable {d : Shape} {ι L : Type} [Fintype ι] [Fintype L]
  {P : Packet d ι L} {f : Fin d.p → Maps d} {A : ι → Maps d} {e : ι} {m C : ℝ}

namespace Energy

private theorem scale {x y : ℕ → ℝ} (h : Asym x y) {r : ℝ} (hr : 0 ≤ r) :
    Asym (fun n => r * x n) (fun n => r * y n) := by
  intro ε hε
  rcases hr.eq_or_lt with he | hp
  · exact Eventually.of_forall fun n => by simp [← he, hε.le]
  filter_upwards [h (ε / r) (div_pos hε hp)] with n hn
  have hb := mul_le_mul_of_nonneg_left hn hr
  rwa [mul_add, mul_div_cancel₀ _ hp.ne'] at hb

private theorem sum {x y : L → ℕ → ℝ} (h : ∀ l, Asym (x l) (y l)) :
    Asym (fun n => ∑ l, x l n) (fun n => ∑ l, y l n) := by
  generalize (Finset.univ : Finset L) = s
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall fun _ => by simpa using hε.le
  | @insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    intro ε hε
    filter_upwards [h l (ε / 2) (half_pos hε), ih (ε / 2) (half_pos hε)] with n hn hs
    linarith only [hn,hs]

/-- Weight used against the probe in the duality estimate. -/
private def x (P : Packet d ι L) (g : Maps d) (i : Fin d.p) (a : ι) (l : L) : ℝ :=
  if P.rep l a = a then P.t l a ^ (d.p - 2) * coeff P l g i a else 0

private def term (P : Packet d ι L) (g : Maps d) (i : Fin d.p) (a : ι) (l : L) : ℝ :=
  if P.rep l a = a then P.t l a ^ (d.p - 2) * (coeff P l g i a)^2 else 0

private def row (P : Packet d ι L) (g : Maps d) (i : Fin d.p) (a : ι) : Probe d :=
  ∑ l, x P g i a l • P.U i l a

private theorem row_good (h : TestOK f A e m C P) (g : Maps d) (i : Fin d.p) (a : ι) :
    good (row P g i a) :=
  good_sum fun l => (h.regular i l a).smul _

private theorem term_nonneg (h : TestOK f A e m C P) (g : Maps d) (i : Fin d.p)
    (a : ι) (l : L) : 0 ≤ term P g i a l := by
  unfold term
  split
  · exact mul_nonneg (pow_nonneg (h.pos l a).le _) (sq_nonneg _)
  · exact le_rfl

/-- An upper estimate before taking the ultralimit. The functions D need not
have limits. -/
private theorem row_asym (h : TestOK f A e m C P) (g : Maps d) (i : Fin d.p) (a : ι) :
    Asym (test (row P g i a) (row P g i a) 1)
      (fun n => ∑ l, term P g i a l * (C * P.μ l n)) := by
  intro ε hε
  refine (sum (fun l => scale (h.second i l a) (term_nonneg h g i a l)) ε hε).mono ?_
  intro n hn
  refine (h.quadratic i a (x P g i a) n).trans (le_trans ?_ hn)
  apply le_of_eq
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold x term
  split <;> ring

/-- The division by the mass causes no loss on zero-mass masks. -/
private theorem row_eval (h : TestOK f A e m C P) {g : Maps d} (hg : uniformD g)
    (i : Fin d.p) (a : ι) :
    tdot (row P g i a) (forms g) = ∑ l, mass P l * term P g i a l := by
  unfold row
  rw [tdot_sum_left (fun l => (h.regular i l a).smul _) hg.good]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tdot_smul (h.regular i l a) hg.good, tdot_symm (P.U i l a) (forms g)]
  unfold x term coeff
  by_cases hm : mass P l = 0
  · simp [hm]
  split
  · field_simp
  · simp

private theorem row_cross (h : TestOK f A e m C P) (g : Maps d) (i : Fin d.p)
    {a b : ι} (hab : a ≠ b) :
    tdot (row P g i a) (row P g i b) = 0 := by
  rw [row, tdot_sum_left (fun l => (h.regular i l a).smul _) (row_good h g i b)]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [tdot_smul (h.regular i l a) (row_good h g i b), tdot_symm, row,
    tdot_sum_left (fun k => (h.regular i k b).smul _) (h.regular i l a)]
  by_cases ha : P.rep l a = a
  · apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [tdot_smul (h.regular i k b) (h.regular i l a)]
    by_cases hb : P.rep k b = b
    · apply mul_eq_zero_of_right
      exact ((h.cross i k l b a hb ha hab.symm).mono_left Nat.hyperfilter_le_atTop).limUnder_eq
    · simp [x,hb]
  · simp [x,ha]

private theorem row_bound (h : TestOK f A e m C P) {g : Maps d} (hg : uniformD g)
    (i : Fin d.p) (a : ι) :
    tdot (row P g i a) (row P g i a) ≤ C * tdot (row P g i a) (forms g) := by
  have ht := row_good h g i a
  have hl : Tendsto (fun n => ∑ l, term P g i a l * (C * P.μ l n)) uf
      (𝓝 (∑ l, term P g i a l * (C * mass P l))) :=
    tendsto_finsetSum _ fun l _ => ((mass_lim h l).const_mul C).const_mul _
  refine (asym_le (row_asym h g i a) (tdot_lim ht ht) hl).trans_eq ?_
  rw [row_eval h hg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem total_eval (h : TestOK f A e m C P) {g : Maps d} (hg : uniformD g)
    (i : Fin d.p) :
    (∑ l, mass P l * cost P l g i) = tdot (∑ a, row P g i a) (forms g) := by
  rw [tdot_sum_left (row_good h g i) hg.good]
  simp_rw [row_eval h hg, cost, Finset.mul_sum, term]
  rw [Finset.sum_comm]

private theorem total_bound (h : TestOK f A e m C P) {g : Maps d} (hg : uniformD g)
    (i : Fin d.p) (hr : ∀ a, tdot (row P g i a) (row P g i a) ≤
      C * tdot (row P g i a) (forms g)) :
    tdot (∑ a, row P g i a) (∑ a, row P g i a) ≤
      C * tdot (∑ a, row P g i a) (forms g) := by
  have hu := row_good h g i
  rw [tdot_sum_left hu (good_sum hu), tdot_sum_left hu hg.good, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [tdot_symm, tdot_sum_left hu (hu a), Finset.sum_eq_single a]
  · exact hr a
  · exact fun _ _ hne => row_cross h g i hne
  · exact fun ha => (ha (Finset.mem_univ a)).elim

private theorem dual_bound {X T : Probe d} (hx : good X) (ht : good T) (hc : 0 ≤ C)
    (h : tdot X X ≤ C * tdot X T) :
    tdot X T ≤ C * tdot T T := by
  by_cases hp : 0 < tdot X T
  · apply le_of_mul_le_mul_left _ hp
    calc
      tdot X T * tdot X T = tdot X T ^ 2 := (pow_two _).symm
      _ ≤ tdot X X * tdot T T := tdot_cauchy hx ht
      _ ≤ (C * tdot X T) * tdot T T := mul_le_mul_of_nonneg_right h (tdot_nonneg ht)
      _ = tdot X T * (C * tdot T T) := by ring
  · exact (le_of_not_gt hp).trans (mul_nonneg hc (tdot_nonneg ht))

end Energy

open Energy in
/-- Uniform energy bound, with each representative counted once on each mask. -/
theorem energy_bound (h : TestOK f A e m C P) (hc : 1 ≤ C)
    {g : Maps d} (hg : uniformD g) (i : Fin d.p) :
    (∑ l, mass P l * cost P l g i) ≤ C * tdot (forms g) (forms g) := by
  rw [total_eval h hg]
  exact dual_bound (good_sum (row_good h g i)) hg.good (zero_le_one.trans hc)
    (total_bound h hg i fun a => row_bound h hg i a)

end Peak.A
