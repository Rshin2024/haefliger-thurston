import Family.WCloseInterface
import Family.CMatProof
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform transfer of the scalar and tensor observables from a net of probes.
The derivative mesh controls the square root of the Jacobian by the estimate
in MatCost. All remaining products use bounds independent of the grid. -/

noncomputable section
namespace HTFamily
open Metric MeasureTheory Filter

private lemma tr_mul {x x' y y' A B M N e : ℝ}
    (hx' : |x'| ≤ A) (hy : |y| ≤ B)
    (hxx : |x - x'| ≤ M * e) (hyy : |y - y'| ≤ N * e) :
    |x * y - x' * y'| ≤ (M * B + A * N) * e := by
  calc
    _ = |(x - x') * y + x' * (y - y')| := by ring_nf
    _ ≤ |(x - x') * y| + |x' * (y - y')| := abs_add_le _ _
    _ ≤ (M * e) * B + A * (N * e) := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul hxx hy (abs_nonneg _) ((abs_nonneg _).trans hxx))
        (mul_le_mul hx' hyy (abs_nonneg _) ((abs_nonneg _).trans hx'))
    _ = _ := by ring

private def trPair (C a b : ℝ) : ℝ := (1 * a + C * b) * a + C * a * b

private lemma tr_pair {C a b e w w' x x' y y' : ℝ}
    (hw' : |w'| ≤ C) (hw : |w - w'| ≤ 1 * e)
    (hx : |x| ≤ a) (hx' : |x'| ≤ a) (hy : |y| ≤ a)
    (hxx : |x - x'| ≤ b * e) (hyy : |y - y'| ≤ b * e) :
    |w * x * y - w' * x' * y'| ≤ trPair C a b * e := by
  have h : |w' * x'| ≤ C * a := by
    rw [abs_mul]
    exact mul_le_mul hw' hx' (abs_nonneg _) ((abs_nonneg _).trans hw')
  exact tr_mul h hy (tr_mul hw' hx hw hxx) hyy

variable {d n : ℕ} {C a b B K : ℝ}

private lemma tr_coord {v : Tensor d} {r : ℝ} (h : ‖v‖ ≤ r) (j : Ind d) :
    |v j| ≤ r := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm v j).trans h

private lemma tr_dot {w w' e : ℝ} {X X' Y Y' : Tensor d}
    (hw' : |w'| ≤ C) (hw : |w - w'| ≤ 1 * e)
    (hX : ‖X‖ ≤ b) (hX' : ‖X'‖ ≤ b) (hY : ‖Y‖ ≤ b)
    (hXX : ‖X - X'‖ ≤ B * e) (hYY : ‖Y - Y'‖ ≤ B * e) :
    |w * dot X Y - w' * dot X' Y'| ≤
      ((Fintype.card (Ind d) : ℝ) * trPair C b B) * e := by
  rw [dot, dot, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Ind d, trPair C b B * e := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_assoc, ← mul_assoc w']
      exact tr_pair hw' hw (tr_coord hX j) (tr_coord hX' j) (tr_coord hY j)
        (tr_coord hXX j) (tr_coord hYY j)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

variable [NeZero d]

private lemma tr_root (hK : 1 ≤ K) (hcost : MatCost d C K) {f g : D d}
    (hf : ctrl C f) (hg : ctrl C g) (y : E d)
    (hD : ‖fderiv ℝ (f : E d → E d) y - fderiv ℝ (g : E d → E d) y‖ ≤ (wh n ^ 6)⁻¹) :
    |Real.sqrt (jac f y) - Real.sqrt (jac g y)| ≤ K * (wh n)⁻¹ := by
  have hw : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hp : 0 < wh n := zero_lt_one.trans_le hw
  refine (hcost.rst _ _ (hf.matOK y) (hg.matOK y)).trans
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hK))
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hD.trans ?_⟩
  rw [inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hw (by decide))

private def trBudget (d : ℕ) (C a b B K : ℝ) : ℝ :=
  ((Fintype.card (Ind d) : ℝ) * trPair C b B + trPair C (K * a) (K * a + K * B)) +
    (1 * b + C * B)

private lemma tr_point {x : E d} {r β L : ℝ} {G : Grid d n}
    (hG : GridData x r β a L G) (z : Cell d n → Tone d)
    (hC : 1 ≤ C) (ha : 0 < a) (hb : 1 ≤ b) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hcost : MatCost d C K)
    (hu : ∀ p : ProbeCfg d C, UnitData p z hG b)
    (close : ∀ f g : D d, ctrl C f → ctrl C g →
      ∀ y, dist (f y) (g y) ≤ (wh n ^ 12)⁻¹ →
        ‖fderiv ℝ (f : E d → E d) y - fderiv ℝ (g : E d → E d) y‖ ≤ (wh n ^ 6)⁻¹ →
        |G.wave z 0 (f y) - G.wave z 0 (g y)| ≤ B * (wh n)⁻¹ ∧
        ∀ i, ‖G.tensor z i f y - G.tensor z i g y‖ ≤ B * (wh n)⁻¹)
    (p q : ProbeCfg d C) (hpq : probeClose p q (waveRadius x r C) n)
    (k : ObsKind d) (y : E d) (hy : y ∈ closedBall (0 : E d) (waveRadius x r C)) :
    |pt p k G z y - pt q k G z y| ≤ trBudget d C a b B K * (wh n)⁻¹ := by
  obtain ⟨hpg, hph, hdg, hdh, hw⟩ := hpq y hy
  obtain ⟨hg0,hgt⟩ := close _ _ p.cg q.cg y hpg hdg
  obtain ⟨hh0,hht⟩ := close _ _ p.ch q.ch y hph hdh
  have hw' : |p.w y - q.w y| ≤ 1 * (wh n)⁻¹ := by simpa only [one_mul] using hw
  have h0 : 0 ≤ (wh n)⁻¹ := by unfold wh; positivity
  have c0 := zero_le_one.trans hC
  have b0 := zero_le_one.trans hb
  have B0 := zero_le_one.trans hB
  have K0 := zero_le_one.trans hK
  have ts (f : D d) (hf : ctrl C f) (i : Fin 2) :
      ‖G.tensor z i f y‖ ≤ b :=
    (hu ⟨f,f,p.w,hf,hf,p.cw,p.lw⟩).ts i y
  have root (f : D d) (hf : ctrl C f) : |Real.sqrt (jac f y)| ≤ K := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hcost.root _ (hf.matOK y)
  have sc (f : D d) (hf : ctrl C f) :
      |Real.sqrt (jac f y) * G.wave z 0 (f y)| ≤ K * a := by
    rw [abs_mul]
    exact mul_le_mul (root f hf) ((hu p).ws 0 _) (abs_nonneg _) K0
  have hweak : 0 ≤ 1 * b + C * B := by positivity
  have hscal : 0 ≤ trPair C (K * a) (K * a + K * B) := by unfold trPair; positivity
  have hgram : 0 ≤ (Fintype.card (Ind d) : ℝ) * trPair C b B := by unfold trPair; positivity
  cases k with
  | gram i j =>
    have hd := tr_dot (q.cw y) hw' (ts _ p.cg i) (ts _ q.cg i) (ts _ p.ch j)
      (hgt i) (hht j)
    by_cases hij : i = j
    · have hs := tr_pair (q.cw y) hw' (sc _ p.cg) (sc _ q.cg) (sc _ p.ch)
        (tr_mul (root _ q.cg) ((hu p).ws 0 _) (tr_root hK hcost p.cg q.cg y hdg) hg0)
        (tr_mul (root _ q.ch) ((hu p).ws 0 _) (tr_root hK hcost p.ch q.ch y hdh) hh0)
      simp only [pt, ite_eq_left hij]
      rw [sub_sub_sub_comm]
      refine (abs_sub _ _).trans ((add_le_add hd hs).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hweak) h0
    · simp only [pt, ite_eq_right hij, sub_zero]
      exact hd.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right hscal).trans (le_add_of_nonneg_right hweak)) h0)
  | weak i l =>
    exact (tr_mul (q.cw y) (tr_coord (ts _ p.cg i) l) hw' (tr_coord (hgt i) l)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hgram hscal)) h0)
  | mass =>
    simp only [pt, sub_self, abs_zero]
    exact mul_nonneg (add_nonneg (add_nonneg hgram hscal) hweak) h0

theorem transfer {d : ℕ} [NeZero d] (env : Envelope d) (hm : MatCosts d)
    (hl : WaveClose d) : Transfer d := by
  intro x r β a L C ε hr _hβ ha hL hC hε
  obtain ⟨b,hb,hu⟩ := env C a hC ha
  obtain ⟨K,hK,hcost⟩ := hm C hC
  obtain ⟨B,hB,close⟩ := hl C a L hC ha hL
  let S := closedBall (0:E d) (waveRadius x r C)
  let T := trBudget d C a b B K
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [hw.eventually (eventually_ge_atTop ((T * volume.real S) / ε))] with n hn
  intro G hG z hz p q hpq k
  have hU (u : ProbeCfg d C) : UnitData u z hG b := hu hr hG u z hz
  have hoff (y : E d) (hy : y ∉ S) : pt p k G z y - pt q k G z y = 0 := by
    have h : waveRadius x r C < ‖y‖ := lt_of_not_ge (fun e => hy (mem_closedBall_zero_iff.mpr e))
    rw [(hU p).po k y h, (hU q).po k y h, sub_self]
  unfold obs
  rw [← integral_sub ((hU p).int k) ((hU q).int k),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff, ← Real.norm_eq_abs]
  calc
    _ ≤ (T * (wh n)⁻¹) * volume.real S := by
      apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
      intro y hy
      rw [Real.norm_eq_abs]
      exact tr_point hG z hC ha hb hB hK hcost hU (close hG z hz) p q hpq k y hy
    _ = (T * volume.real S) * (wh n)⁻¹ := by ring
    _ ≤ ε := by
      have hp : 0 < wh n := by unfold wh; positivity
      rw [← div_eq_mul_inv, div_le_iff₀ hp, mul_comm ε (wh n)]
      exact (div_le_iff₀ hε).mp hn

end HTFamily
