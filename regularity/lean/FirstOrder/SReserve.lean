import FirstOrder.SBase
import TransportCore.AssemblyRoute
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exponential radial addresses and the separation of closed reserves. -/

noncomputable section
namespace HTFirst.S
open FiniteTransport Metric FiniteOrderTools.Assembly

variable {n : ℕ} {e : E n} {δ q p c c' : ℝ}

theorem radius_pos (δ q : ℝ) : 0 < radius δ q :=
  Real.exp_pos _

theorem radius_le_one (hδ : 0 ≤ δ) (hq : 0 ≤ q) : radius δ q ≤ 1 := by
  unfold radius
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ hq))

theorem radius_add (δ q h : ℝ) : radius δ (q + h) = radius δ h * radius δ q := by
  unfold radius
  rw [← Real.exp_add]
  congr 1
  ring

theorem radius_anti (hδ : 0 ≤ δ) (hqp : q ≤ p) : radius δ p ≤ radius δ q :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hqp hδ))

/-- The larger of the two radial coordinates pays for either clearance. -/
theorem radius_gap (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (h : c ≤ p - q) : radius δ q * (δ * c / 2) ≤ radius δ q - radius δ p := by
  have hdec := radius_anti hδ.le (show q ≤ p by linarith)
  have hstep : radius δ p * (δ * c + 1) ≤ radius δ q := by
    calc
      _ ≤ radius δ p * Real.exp (δ * (p - q)) :=
        mul_le_mul_of_nonneg_left
          ((add_le_add_left (mul_le_mul_of_nonneg_left h hδ.le) 1).trans
            (Real.add_one_le_exp _)) (radius_pos δ p).le
      _ = radius δ q := by
        unfold radius
        rw [← Real.exp_add]
        congr 1
        ring
  have hmul := mul_nonneg (sub_nonneg.mpr (mul_le_one₀ hδ1 hc.le hc1))
    (sub_nonneg.mpr hdec)
  nlinarith only [hmul, hstep]

theorem radius_clearance (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (h : c ≤ |q - p|) : radius δ q * (δ * c / 2) ≤ |radius δ q - radius δ p| := by
  rcases le_total q p with hqp | hpq
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqp)] at h
    exact (radius_gap hδ hδ1 hc hc1 h).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at h
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (radius_anti hδ.le hpq) (by positivity)).trans
      ((radius_gap hδ hδ1 hc hc1 h).trans (le_abs_self _))

theorem radius_disjoint (he : ‖e‖ = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hc' : 0 < c') (hc'1 : c' ≤ 1)
    (h : c ≤ |q - p|) (h' : c' ≤ |q - p|) :
    Disjoint (closedBall (radius δ q • e) (radius δ q * (δ * c / 16)))
      (closedBall (radius δ p • e) (radius δ p * (δ * c' / 16))) := by
  apply closedBall_disjoint_closedBall
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one]
  have hq := radius_clearance hδ hδ1 hc hc1 h
  have hp := radius_clearance hδ hδ1 hc' hc'1 (show c' ≤ |p - q| by rwa [abs_sub_comm])
  rw [abs_sub_comm] at hp
  have hpos := mul_pos (radius_pos δ q) (mul_pos hδ hc)
  nlinarith only [hp, hq, hpos]

theorem reserve_disjoint (he : ‖e‖ = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : 1 ≤ |q - p|) :
    Disjoint (closedBall (radius δ q • e) (δ * radius δ q / 16))
      (closedBall (radius δ p • e) (δ * radius δ p / 16)) := by
  rw [show δ * radius δ q / 16 = radius δ q * (δ * 1 / 16) by ring,
      show δ * radius δ p / 16 = radius δ p * (δ * 1 / 16) by ring]
  exact radius_disjoint he hδ hδ1 zero_lt_one le_rfl zero_lt_one le_rfl h h

theorem reserve_pairwise {I : Type} (he : ‖e‖ = 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a : I → ℕ} (ha : Address.Separated a) :
    Pairwise fun i j => Disjoint
      (closedBall (radius δ (a i) • e) (δ * radius δ (a i) / 16))
      (closedBall (radius δ (a j) • e) (δ * radius δ (a j) / 16)) := by
  intro i j hij
  apply reserve_disjoint he hδ hδ1
  rcases ha i j hij with h | h
  · have hcast : (a i : ℝ) + 10 ≤ a j := by exact_mod_cast h
    apply le_trans _ (neg_le_abs _)
    linarith
  · have hcast : (a j : ℝ) + 10 ≤ a i := by exact_mod_cast h
    apply le_trans _ (le_abs_self _)
    linarith

/-- A single threshold works for all the allowed increments. -/
theorem radius_close (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → t ≤ b →
      ∀ h : ℝ, Address.Allowed h → |radius t h - 1| ≤ δ := by
  obtain ⟨b, hb, he⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt : ContinuousAt Real.exp 0) δ hδ
  refine ⟨b / 2, half_pos hb, ?_⟩
  intro t ht htb h hh
  have hbound : |h| ≤ 1 := by
    rcases hh with rfl | rfl | rfl
    · rw [abs_le]
      constructor <;> linarith [Address.root.1, Address.root.2]
    · simp
    · simp
  have hdist : dist (-(t * h)) 0 < b := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht hbound).trans_lt (htb.trans_lt (half_lt_self hb))
  simpa only [radius, Real.dist_eq, Real.exp_zero] using (he hdist).le

end HTFirst.S
