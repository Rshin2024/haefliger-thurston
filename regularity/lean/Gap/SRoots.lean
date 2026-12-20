import Gap.SBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Root localization for the affine-chart displacement polynomial. -/

noncomputable section
namespace Gap.S

variable {N X R : ℝ} {A : Mat ℝ}

private theorem root_disc (hd : A.det = 1) (x : ℝ) :
    A.delta = (A.a - A.d - 2*A.c*x)^2 + 4*A.c*quad A x := by
  unfold Mat.delta Mat.tr quad
  unfold Mat.det at hd
  linear_combination 4 * hd

private theorem root_pos_disc (h : Params N X R) (hd : A.det = 1) (hb : A.Bound X)
    (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2) {x : ℝ} (hx : x ∈ region A N X) :
    0 ≤ A.delta := by
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have hN : 0 < N := zero_lt_one.trans_le h.n
  by_contra! hneg
  have bound : |A.delta| ≤ 4 * |A.c| * |quad A x| := by
    have hq := neg_le_abs (A.c * quad A x)
    rw [abs_mul] at hq
    rw [abs_of_neg hneg, root_disc hd x]
    nlinarith only [hq, sq_nonneg (A.a - A.d - 2*A.c*x)]
  have thin : (N*R)^2 ≤ N := by
    rw [mul_pow, sq N, mul_assoc]
    exact mul_le_of_le_one_right hN.le h.thin
  have hq := (le_div_iff₀ hN).mp hx.2
  have big := hgap.trans (mul_le_mul_of_nonneg_left thin (abs_nonneg _))
  have small : |A.delta| * N ≤ 28*X^2 := by
    refine (mul_le_mul_of_nonneg_right bound hN.le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hb.2.2.1 (by norm_num : (0:ℝ) ≤ 4))
      hq (mul_nonneg (abs_nonneg _) hN.le) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  nlinarith only [big, small, sq_pos_of_pos hX]

private theorem root_gap (h : Params N X R) (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2)
    {y : ℝ} (hy : y^2 = A.delta) : 16*X ≤ |y| * (N*R) := by
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (zero_le_one.trans h.width))
  rw [mul_pow, mul_pow, sq_abs]
  rw [← hy, abs_of_nonneg (sq_nonneg _)] at hgap
  linarith only [hgap]

private theorem root_of_eq (h : Params N X R) (hd : A.det = 1) (hb : A.Bound X)
    (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2)
    {r : ℝ} (hr : |r| ≤ 7) (he : quad A r = 0) : Root A N R r := by
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have d0 : (A.a - A.c*r) * A.den r = 1 := by
    unfold Mat.den
    unfold Mat.det at hd
    unfold quad at he
    linear_combination hd + A.c * he
  have dn : 0 < |A.den r| := abs_pos.mpr (right_ne_zero_of_mul_eq_one d0)
  have db : |A.den r| ≤ 8*X := by
    refine (abs_add_le (A.c*r) A.d).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul hb.2.2.1 hr (abs_nonneg _) hX.le) hb.2.2.2).trans
      (le_of_eq (by ring))
  have dg : (A.a - A.d - 2*A.c*r)^2 = A.delta := by
    rw [root_disc hd r, he, mul_zero, add_zero]
  refine ⟨hr, he, ?_⟩
  rw [slope, abs_div, div_mul_eq_mul_div, le_div_iff₀ dn, one_mul]
  exact db.trans ((by linarith only [hX] : 8*X ≤ 16*X).trans (root_gap h hgap dg))

private theorem root_near (h : Params N X R) (hd : A.det = 1) (hb : A.Bound X)
    (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2) {x : ℝ} (hx : x ∈ region A N X) :
    ∃ r, Root A N R r ∧ |x-r| ≤ R := by
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have hN : 0 < N := zero_lt_one.trans_le h.n
  have hNR : 0 < N * R := zero_lt_one.trans_le h.width
  have hD := root_pos_disc h hd hb hgap hx
  let d := A.a - A.d - 2*A.c*x
  let z := Real.sqrt A.delta
  have hz : z^2 = A.delta := Real.sq_sqrt hD
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hsign : ∃ t : ℝ, t^2 = A.delta ∧ |z| ≤ |d+t| := by
    rcases le_total 0 d with hd0|hd0
    · exact ⟨z, hz, (abs_of_nonneg hz0).le.trans
        ((le_add_of_nonneg_left hd0).trans (le_abs_self _))⟩
    · refine ⟨-z, by rw [neg_sq, hz], ?_⟩
      rw [abs_of_nonneg hz0]
      exact (show z ≤ -(d + -z) by linarith only [hd0]).trans (neg_le_abs _)
  obtain ⟨t, ht, hdt⟩ := hsign
  let u := d + t
  have hu : 16 * X ≤ |u| * (N*R) :=
    (root_gap h hgap hz).trans (mul_le_mul_of_nonneg_right hdt hNR.le)
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hu
    linarith only [hX, hu]
  have hu2 : u^2 = 2*d*u + 4*A.c*quad A x := by
    have ed : A.delta = d^2 + 4*A.c*quad A x := root_disc hd x
    change (d+t)^2 = 2*d*(d+t) + 4*A.c*quad A x
    linear_combination ht + ed
  let y := 2 * quad A x / u
  have hy : y*u = 2 * quad A x := div_mul_cancel₀ _ hu0
  have hR : |y| ≤ R := by
    rw [show y = 2 * quad A x / u from rfl, abs_div, div_le_iff₀ (abs_pos.mpr hu0),
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply le_of_mul_le_mul_right _ hN
    linarith only [hu, (le_div_iff₀ hN).mp hx.2, hX]
  have root : quad A (x-y) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu0)
    rw [zero_mul]
    calc
      _ = quad A x * u^2 - d*(y*u)*u - A.c*(y*u)^2 := by
        unfold quad d
        ring
      _ = 0 := by rw [hy, hu2]; ring
  have hsmall : R ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right h.width h.r.le
    linarith only [h1, h.thin]
  have hbd : |x - y| ≤ 7 := (abs_sub x y).trans
    ((add_le_add hx.1 (hR.trans hsmall)).trans (by norm_num))
  exact ⟨x-y, root_of_eq h hd hb hgap hbd root, by rwa [sub_sub_cancel]⟩

private theorem roots_diff (hd : A.det = 1) (h : Params N X R)
    (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2)
    {r s : ℝ} (hr : Root A N R r) (hs : Root A N R s) (hne : r ≠ s) :
    A.a - A.d = A.c*(r+s) ∧ 16*X ≤ |A.c| * |r-s| * (N*R) := by
  have eq : (r - s) * (A.a - A.d - A.c*(r+s)) = 0 := by
    rw [show (r - s) * (A.a - A.d - A.c*(r+s)) = quad A r - quad A s by
          unfold quad; ring, hr.eq, hs.eq, sub_self]
  have ed := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne))
  refine ⟨ed, ?_⟩
  have hg : (A.c * (r-s))^2 = A.delta := by
    rw [root_disc hd s, hs.eq, mul_zero, add_zero, ed]
    ring
  rw [← abs_mul]
  exact root_gap h hgap hg

private theorem roots_apart (h : Params N X R) (hd : A.det = 1) (hb : A.Bound X)
    (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2)
    {r s : ℝ} (hr : Root A N R r) (hs : Root A N R s) (hne : r ≠ s) :
    2*R < |r-s| := by
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have hNR : 0 < N * R := zero_lt_one.trans_le h.width
  by_contra! hle
  have h1 := ((roots_diff hd h hgap hr hs hne).2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hb.2.2.1 hle (abs_nonneg _) hX.le) hNR.le)
  linarith only [h1, mul_le_mul_of_nonneg_left h.thin hX.le, hX]

private theorem roots_finset (h : Params N X R) (hd : A.det = 1)
    (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2) :
    ∃ T : Finset ℝ, T.card ≤ 2 ∧ ∀ r, r ∈ T ↔ Root A N R r := by
  classical
  by_cases e : ∃ r, Root A N R r
  · obtain ⟨r, hr⟩ := e
    by_cases f : ∃ s, Root A N R s ∧ r ≠ s
    · obtain ⟨s, hs, hrs⟩ := f
      obtain ⟨he, hb⟩ := roots_diff hd h hgap hr hs hrs
      have hc : A.c ≠ 0 := by
        intro h0
        rw [h0, abs_zero, zero_mul, zero_mul] at hb
        linarith only [h.x, hb]
      refine ⟨{r,s}, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simpa using hrs), Finset.card_singleton]
      intro t
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact hr
        · exact hs
      intro ht
      by_cases hrt : r = t
      · exact Or.inl hrt.symm
      have hte := (roots_diff hd h hgap hr ht hrt).1
      exact Or.inr (add_left_cancel (mul_left_cancel₀ hc (hte.symm.trans he)))
    · refine ⟨{r}, by simp, fun t => ?_⟩
      rw [Finset.mem_singleton]
      exact ⟨fun e => e.symm ▸ hr, fun ht =>
        (not_ne_iff.mp (fun hn => f ⟨t, ht, hn⟩)).symm⟩
  · exact ⟨∅, by simp, fun r =>
      iff_of_false (Finset.notMem_empty r) (fun hr => e ⟨r, hr⟩)⟩

/-- A near return is within R of a simple fixed point. The same
stable quadratic formula works when the quadratic coefficient vanishes. -/
theorem roots_cover {N X R : ℝ} {A : Mat ℝ} (h : Params N X R)
    (hd : A.det = 1) (hb : A.Bound X)
    (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2) :
    ∃ T : Finset ℝ, T.card ≤ 2 ∧ (∀ r ∈ T, Root A N R r) ∧
      (∀ r ∈ T, ∀ s ∈ T, r ≠ s → 2*R < |r-s|) ∧
      (∀ x ∈ region A N X, ∃ r ∈ T, |x-r| ≤ R) := by
  obtain ⟨T, hT, mem⟩ := roots_finset h hd hgap
  refine ⟨T, hT, fun r => (mem r).mp, fun r hr s hs =>
    roots_apart h hd hb hgap ((mem r).mp hr) ((mem s).mp hs), ?_⟩
  intro x hx
  obtain ⟨r, hr, hx'⟩ := root_near h hd hb hgap hx
  exact ⟨r, (mem r).mpr hr, hx'⟩

end Gap.S
