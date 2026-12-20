import Peak.PBlockDefs
import Peak.CEntry
import Peak.CGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Changing one cell affects a scalar observation only on two small inverse images. -/
namespace Peak.P
open Metric MeasureTheory

variable {d : Shape} {n J : ℕ} {G : Grid d n} {C : ℝ}
    {z z' : Cell d n → Tone d} {i : Cell d n}

private theorem probe_eq_off (hs : ∀ j, j ≠ i → z j = z' j)
    {g : D d} {y : E d} (hy : G.bump i (g y) = 0) (l : Fin d.p) (W : Weight d) :
    G.probe z l g W y = G.probe z' l g W y := by
  funext v
  unfold Grid.probe
  apply congrArg (fun t : ℝ => jac g y * t)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp [hy]
  · rw [hs j h]

private theorem point_eq_off (p : ProbeCfg G C J) (k : ObsKind d)
    (hs : ∀ j, j ≠ i → z j = z' j) {y : E d}
    (hg : G.bump i (p.g y) = 0) (hh : G.bump i (p.h y) = 0) :
    point p k z y = point p k z' y := by
  cases k with
  | gram l m =>
    simp only [point, probe_eq_off hs hg, probe_eq_off hs hh]
  | first =>
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      simp [Grid.firstCell, hg]
    · rw [hs j h]
  | second l =>
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      simp [Grid.secondCell, hg]
    · rw [hs j h]

private theorem two_balls (y w : E d) {R : ℝ} (hr : 0 ≤ R) :
    volume.real (closedBall y R ∪ closedBall w R) ≤
      2 * (R ^ d.n * volume.real (ball (0 : E d) 1)) := by
  apply (measureReal_union_le _ _).trans
  rw [Measure.addHaar_real_closedBall volume y hr, Measure.addHaar_real_closedBall volume w hr,
    finrank_euclideanSpace_fin, two_mul]

theorem influence (d : Shape) (henv : Envelope d) (hint : Integrals d) : Influence d := by
  intro x r β a L C J _ _ ha hL hC
  obtain ⟨A, hA, env⟩ := henv a C ha hC
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hl : 0 < L := zero_lt_one.trans_le hL
  have ha' : 0 < A := zero_lt_one.trans_le hA
  have hbase : 0 < volume.real (ball (0 : E d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E d) zero_lt_one).ne' measure_ball_lt_top.ne
  let B := A + A
  have hB : 0 < B := add_pos ha' ha'
  refine ⟨B * (2 * (((C+1)*L)^d.n * volume.real (ball (0 : E d) 1))), by positivity, ?_⟩
  intro n G hG p k z z' hz hz' i hs
  let R := (C+1) * (L * (wh n ^ 8)⁻¹)
  let b := G.center i
  let S := closedBall (p.g.symm b) R ∪ closedBall (p.h.symm b) R
  have hn : 0 < wh n := by unfold wh; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : IsCompact S := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hit {g : D d} (hg : ctrl C g) (y : E d) (hy : G.bump i (g y) ≠ 0) :
      y ∈ closedBall (g.symm b) R := by
    apply mem_closedBall.mpr
    have he : dist (g.symm (g y)) (g.symm b) ≤ (C+1) * dist (g y) b :=
      hg.inv.dist_le (g y) b
    rw [g.symm_apply_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (mem_closedBall.mp (hG.outer i (subset_tsupport _ hy))) (by positivity))
  have hzero (y : E d) (hy : y ∉ S) : point p k z y - point p k z' y = 0 := by
    apply sub_eq_zero.mpr
    apply point_eq_off p k hs
    · exact by_contra fun h => hy (Or.inl (hit p.cg y h))
    · exact by_contra fun h => hy (Or.inr (hit p.ch y h))
  rw [obs_eq, obs_eq, ← integral_sub (hint hL hC hG p k hz) (hint hL hC hG p k hz'),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  have hb (y : E d) (_ : y ∈ S) : ‖point p k z y - point p k z' y‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (env hG p k hz y).1 (env hG p k hz' y).1)
  apply (norm_setIntegral_le_of_norm_le_const hS.measure_lt_top hb).trans
  apply (mul_le_mul_of_nonneg_left (two_balls (p.g.symm b) (p.h.symm b) hR) hB.le).trans
  unfold R
  rw [← mul_assoc (C+1) L _, mul_pow, inv_pow, ← pow_mul]
  exact le_of_eq (by ring)

end Peak.P
