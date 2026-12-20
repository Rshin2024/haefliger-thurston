import Peak.QBound

/-! At most two cells contribute. Outside a fixed ball there are none. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}

variable {x : E d} {r β a L C M B τ : ℝ} {G : Grid d n} {g h : D d} {W : Weight d}

private lemma hit_sum (hG : GridData x r β a L G) (v : E d) {b : ℝ} (hb : 0 ≤ b) :
    (∑ j, if G.bump j v = 0 then 0 else b) ≤ b := by
  by_cases h : ∃ j, G.bump j v ≠ 0
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hk
      have hz : G.bump k v = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp (hG.sep hk) (subset_tsupport _ hn) (subset_tsupport _ hj)
      simp [hz]
    · simp
  · push Not at h
    simpa [h] using hb

/-- Only cells hit at one of the two points can contribute to the difference. -/
private lemma two_hits (hG : GridData x r β a L G) (v w : E d)
    {b : ℝ} (hb : 0 ≤ b) (p : Cell d n → ℝ)
    (off : ∀ j, G.bump j v = 0 → G.bump j w = 0 → p j = 0)
    (hd : ∀ j, |p j| ≤ b) :
    |∑ j, p j| ≤ 2 * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, ((if G.bump j v = 0 then 0 else b) +
              (if G.bump j w = 0 then 0 else b)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hv : G.bump j v = 0
      · by_cases hw : G.bump j w = 0
        · simp [hv, hw, off j hv hw]
        · simpa [hv, hw] using hd j
      · by_cases hw : G.bump j w = 0
        · simpa [hv, hw] using hd j
        · simpa [hv, hw] using (hd j).trans (le_add_of_nonneg_right hb)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, two_mul b]
      exact add_le_add (hit_sum hG v hb) (hit_sum hG w hb)

variable {Ω : Type} [Fintype Ω] {u : Fin n → Ω → Tone d} {K η : ℝ}

lemma defect_off (hG : GridData x r β a L G) (hg : ctrl C g) (hh : ctrl C h)
    (W : Weight d) (i : Fin d.p) (y : E d) (hy : max C (‖x‖+r) < ‖y‖) :
    defect G u i g h W y = 0 := by
  have hn : y ∉ closedBall (0:E d) C := by
    simpa only [mem_closedBall, dist_zero_right, not_le] using (le_max_left _ _).trans_lt hy
  have hm (q : Cell d n) : G.bump q y = 0 := by
    by_contra he
    have hd := mem_closedBall.mp (hG.loc q (subset_tsupport _ he))
    rw [dist_eq_norm] at hd
    exact absurd ((le_max_right _ _).trans_lt hy)
      (not_lt_of_ge (by linarith only [hd,norm_sub_norm_le y x]))
  rw [expand]
  exact Finset.sum_eq_zero fun q _ => local_zero u i g h W y q
    (by rw [hg.1.supp _ hn, hm]) (by rw [hh.1.supp _ hn, hm])

lemma defect_est [Nonempty Ω] (hG : GridData x r β a L G) (hg : ctrl C g) (hh : ctrl C h)
    (hb : OneBound d C a L M) (hm : 0 ≤ M)
    (hw : ∀ k y, |W k y| ≤ 1)
    (hl : ∀ k, k < n → ∀ y z, |W k y - W k z| ≤ band n k * dist y z)
    (hc : Close n B g h W) (hτ : ∀ k, B*n ≤ band n k * τ)
    (hn : 0 < n) (hB : 0 ≤ B) (hu : ToneLaw n K η u)
    (i : Fin d.p) (y : E d) :
    |defect G u i g h W y| ≤ 2*M*(rate B n + pay g h τ y) := by
  have hp : 0 ≤ rate B n := by unfold rate; positivity
  rw [expand, mul_assoc 2 M]
  exact two_hits hG (g y) (h y) (mul_nonneg hm (add_nonneg hp (pay_nonneg g h τ y))) _
    (fun q => local_zero u i g h W y q)
    (fun q => per_cell hG hg hh hb hm hw hl hc hτ hn hB hu q i y)

end Peak.Q
