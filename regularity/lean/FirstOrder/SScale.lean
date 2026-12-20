import FirstOrder.Base
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two finite homothety sweeps inside a single reserved ball. -/
noncomputable section
namespace HTFirst.S
open FiniteTransport Metric

variable {n : ℕ}

/-- A sweep chart is centered at `center j` with linear part `l * scale j`.
The displacement template uses the fixed offset `v` from the reserve center. -/
structure Sweep (c : E n) (B b ε : ℝ) (N : ℕ) where
  center : ℕ → E n
  scale : ℕ → ℝ
  v : E n
  v_le : ‖v‖ ≤ B / 4
  pos : ∀ j, 0 < scale j
  le : ∀ j, scale j ≤ 1
  inside : ∀ j, j ≤ N → closedBall (center j) (b * scale j) ⊆ closedBall c (B / 2)
  apart : ∀ j k, j ≤ N → k ≤ N → j ≠ k →
    Disjoint (closedBall (center j) (b * scale j)) (closedBall (center k) (b * scale k))
  step : ∀ j (l : ℝ) (x : E n),
    c + v + (1-ε) • (center j + (l * scale j) • x - (c + v)) =
      center (j+1) + (l * scale (j+1)) • x

/-- The two sweeps share an endpoint. One final centered contraction gives `b'`. -/
structure Scale (c : E n) (B b b' ε : ℝ) where
  N : ℕ
  h : ℝ
  out : Sweep c B b ε N
  back : Sweep c B b ε N
  start : out.center 0 = c
  start_scale : out.scale 0 = 1
  join : back.center 0 = out.center N
  join_scale : back.scale 0 = out.scale N
  finish : back.center N = c
  finish_scale : b * back.scale N * h = b'
  h_lo : (1-ε)^2 < h
  h_hi : h ≤ 1
  h_pos : 0 < h
  h_bound : |h-1| ≤ 2*ε

private lemma scalePower {b b' t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hb' : 0 < b') (hb : b' ≤ b) :
    ∃ (N : ℕ) (h : ℝ), t^2 < h ∧ h ≤ 1 ∧ b * (t^N * t^N) * h = b' := by
  have hb₀ : 0 < b := hb'.trans_le hb
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hb' hb₀) ((div_le_one hb₀).mpr hb)
    (show 0 < t * t from mul_pos ht ht) ((mul_le_of_le_one_left ht.le ht'.le).trans_lt ht')
  rw [pow_succ, mul_pow] at hN
  rw [mul_pow] at hN'
  have hp : 0 < b * (t ^ N * t ^ N) := by positivity
  refine ⟨N, b' / (b * (t^N * t^N)), (lt_div_iff₀ hp).mpr ?_,
    (div_le_one hp).mpr ?_, mul_div_cancel₀ _ hp.ne'⟩
  · rw [lt_div_iff₀ hb₀] at hN
    convert hN using 1
    ring
  · rw [div_le_iff₀ hb₀] at hN'
    rwa [mul_comm b]

private lemma scaleApart {c w : E n} {B b ε s q : ℝ}
    (hw : ‖w‖ = B / 4) (hB : 0 < B) (hε : 0 < ε) (hε' : ε < 1)
    (hb : 0 < b) (hfit : b ≤ ε*B/64) (hq : q ≤ 1)
    {j k : ℕ} (hjk : j < k) :
    Disjoint (closedBall (c + ((1-ε)^j - s) • w) (b * (q * (1-ε)^j)))
      (closedBall (c + ((1-ε)^k - s) • w) (b * (q * (1-ε)^k))) := by
  have ht : 0 < 1 - ε := sub_pos.mpr hε'
  have ht' : 1 - ε ≤ 1 := by linarith
  have hkj : (1-ε)^k ≤ (1-ε)^j := pow_le_pow_of_le_one ht.le ht' hjk.le
  have hgap : (1-ε)^k ≤ (1-ε)^j * (1-ε) := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one ht.le ht' hjk
  have hj : 0 < (1-ε)^j := pow_pos ht _
  have hstep : 2 * b < ε * (B/4) := by nlinarith [mul_pos hε hB]
  apply closedBall_disjoint_closedBall
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hkj), hw]
  calc
    _ ≤ b * (1-ε)^j + b * (1-ε)^j := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hj.le hq) hb.le
      · exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (pow_pos ht k).le hq).trans hkj) hb.le
    _ = 2 * b * (1-ε)^j := by ring
    _ < ε * (B/4) * (1-ε)^j := mul_lt_mul_of_pos_right hstep hj
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hgap hB.le]

private def makeSweep (c w : E n) (N : ℕ) {B b ε : ℝ} (s q : ℝ)
    (hw : ‖w‖ = B/4) (hB : 0 < B) (hε : 0 < ε) (hε' : ε < 1)
    (hb : 0 < b) (hfit : b ≤ ε*B/64) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1) : Sweep c B b ε N where
  center j := c + ((1-ε)^j - s) • w
  scale j := q * (1-ε)^j
  v := (-s) • w
  v_le := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs, hw]
    exact mul_le_of_le_one_left (by positivity) hs'
  pos j := mul_pos hq (pow_pos (sub_pos.mpr hε') j)
  le j := mul_le_one₀ hq' (pow_pos (sub_pos.mpr hε') j).le
    (pow_le_one₀ (sub_nonneg.mpr hε'.le) (by linarith))
  inside j _ := by
    have ht : 0 < 1 - ε := sub_pos.mpr hε'
    have hj := pow_pos ht j
    have hu : (1-ε)^j ≤ 1 := pow_le_one₀ ht.le (by linarith)
    have hm : |(1-ε)^j - s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hl : q * (1-ε)^j ≤ 1 := mul_le_one₀ hq' hj.le hu
    apply closedBall_subset_closedBall'
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hw]
    have hb' : b ≤ B/4 := by nlinarith [mul_lt_mul_of_pos_right hε' hB]
    exact (add_le_add ((mul_le_of_le_one_right hb.le hl).trans hb')
      (mul_le_of_le_one_left (by positivity) hm)).trans (by linarith)
  apart j k _ _ h := by
    rcases lt_or_gt_of_ne h with hlt|hgt
    · exact scaleApart hw hB hε hε' hb hfit hq' hlt
    · exact (scaleApart hw hB hε hε' hb hfit hq' hgt).symm
  step j l x := by
    rw [pow_succ]
    module

theorem scale_exists (c e : E n) {B b b' ε : ℝ}
    (he : ‖e‖ = 1) (hB : 0 < B) (hε : 0 < ε) (hε' : ε < 1)
    (hb' : 0 < b') (hb : b' ≤ b) (hfit : b ≤ ε*B/64) :
    Nonempty (Scale c B b b' ε) := by
  let t := 1 - ε
  have ht : 0 < t := sub_pos.mpr hε'
  have ht' : t < 1 := sub_lt_self 1 hε
  have hb₀ : 0 < b := hb'.trans_le hb
  obtain ⟨N,h,hlo,hhi,hend⟩ := scalePower ht ht' hb' hb
  let u := (B / 4) • e
  have hu : ‖u‖ = B/4 := by
    rw [show u = (B/4) • e from rfl, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have htN := pow_pos ht N
  have htN' := pow_le_one₀ ht.le ht'.le (n := N)
  let a := makeSweep c (-u) N 1 1 ((norm_neg u).trans hu)
    hB hε hε' hb₀ hfit zero_le_one le_rfl zero_lt_one le_rfl
  let z := makeSweep c u N (t^N) (t^N) hu hB hε hε' hb₀ hfit htN.le htN' htN htN'
  refine ⟨⟨N,h,a,z,?_,?_,?_,?_,?_,hend,hlo,hhi,(sq_nonneg t).trans_lt hlo,?_⟩⟩
  · simp [a, makeSweep]
  · simp [a, makeSweep]
  · simp only [a, z, makeSweep, t, pow_zero, smul_neg]
    module
  · simp [a, z, makeSweep, t]
  · simp [z, makeSweep, t]
  · rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
    dsimp [t] at hlo
    nlinarith [sq_nonneg ε]

/-- The centered terminal map applies to the linear scales of charts, even
when the support bound of their common input is different from one. -/
theorem Scale.finish_step {c : E n} {B b b' ε l l' P : ℝ}
    (s : Scale c B b b' ε) (hP : 0 < P) (hb : b = l * P) (hb' : b' = l' * P)
    (x : E n) :
    c + (0 : E n) + s.h • (s.back.center s.N + (l * s.back.scale s.N) • x - (c + 0)) =
      c + l' • x := by
  subst b
  have he : s.h * (l * s.back.scale s.N) = l' := by
    apply mul_right_cancel₀ hP.ne'
    calc
      _ = (l * P) * s.back.scale s.N * s.h := by ring
      _ = l' * P := s.finish_scale.trans hb'
  rw [s.finish, add_zero, add_sub_cancel_left, smul_smul, he]

/-- Every point used by the affine chart is in the constant region of the cutoff. -/
theorem Sweep.chart_inside {c : E n} {B b ε l P : ℝ} {N : ℕ}
    (s : Sweep c B b ε N) (hl : 0 < l) (hb : b = l * P)
    {j : ℕ} (hj : j ≤ N) {x : E n} (hx : ‖x‖ ≤ P) :
    s.center j + (l * s.scale j) • x ∈ closedBall c (B / 2) := by
  subst b
  apply s.inside j hj
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos hl (s.pos j))]
  exact (mul_le_mul_of_nonneg_left hx (mul_pos hl (s.pos j)).le).trans_eq (by ring)

end HTFirst.S
