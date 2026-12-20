import Family.WBounds
import Family.WVolume
import Family.CEntry
import Family.CGroup

/-! A change in one coordinate of the sample affects an observation only
on three disks of radius O(wh n ^ (-8)) in dimension 2d. -/

noncomputable section
namespace HTFamily
open Equiv Metric MeasureTheory

variable {d n : ℕ} {G : Grid d n} {z z' : Cell d n → Tone d} {i : Cell d n}

private theorem influence_wave (hs : ∀ j, j ≠ i → z j = z' j)
    {y : E d} (hy : G.bump i y = 0) (l : Fin 2) :
    G.wave z l y = G.wave z' l y := by
  unfold Grid.wave
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp [hy]
  · rw [hs j h]

private theorem influence_tensor (hs : ∀ j, j ≠ i → z j = z' j)
    {g : D d} {y : E d} (hy : G.bump i (g y) = 0) (l : Fin 2) :
    G.tensor z l g y = G.tensor z' l g y := by
  funext v
  unfold Grid.tensor
  apply congrArg (fun t : ℝ => jac g y * t)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp [hy]
  · rw [hs j h]

private theorem influence_disks (y z w : E d) {R : ℝ} (hr : 0 ≤ R) :
    volume.real (closedBall y R ∪ closedBall z R ∪ closedBall w R) ≤
      3 * (R ^ (2*d) * baseMass d 1) := by
  have hv (x : E d) : volume.real (closedBall x R) = R ^ (2*d) * baseMass d 1 := by
    rw [Measure.addHaar_real_closedBall volume x hr, finrank_euclideanSpace_fin]
    rfl
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (measureReal_union_le _ _) le_rfl).trans
  rw [hv, hv, hv]
  exact le_of_eq (by ring)

theorem influence {d : ℕ} [NeZero d] (env : Envelope d) : Influence d := by
  intro x r β a L C hr _ ha hL hC
  obtain ⟨A, hA, henv⟩ := env C a hC ha
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hbase : 0 < baseMass d 1 := baseMass_pos d zero_lt_one
  let B := A + A
  have hB : 0 < B := add_pos (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hA)
  refine ⟨B * (3 * (((C+1)*L)^(2*d) * baseMass d 1)), by positivity, ?_⟩
  intro n G hG p k z z' hz hz' i hs
  let R := (C+1) * (L * (wh n ^ 8)⁻¹)
  let b := G.center i
  let S := closedBall b R ∪ closedBall (p.g.symm b) R ∪ closedBall (p.h.symm b) R
  have hn : 0 < wh n := by unfold wh; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : IsCompact S :=
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).union
      (isCompact_closedBall _ _)
  have loc {y : E d} (hy : G.bump i y ≠ 0) : dist y b ≤ L * (wh n ^ 8)⁻¹ :=
    mem_closedBall.mp (hG.outer i (subset_tsupport _ hy))
  have hit {g : D d} (hg : ctrl C g) (y : E d) (hy : G.bump i (g y) ≠ 0) :
      y ∈ closedBall (g.symm b) R := by
    apply mem_closedBall.mpr
    have he : dist (g.symm (g y)) (g.symm b) ≤ (C+1) * dist (g y) b :=
      hg.inv.dist_le (g y) b
    rw [g.symm_apply_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_left (loc hy) (by positivity))
  have hzero (y : E d) (hy : y ∉ S) : pt p k G z y - pt p k G z' y = 0 := by
    have h0 : G.bump i y = 0 := by
      by_contra hh
      apply hy
      left; left
      exact mem_closedBall.mpr ((loc hh).trans
        (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ C+1)))
    have hg : G.bump i (p.g y) = 0 := by
      by_contra hh
      exact hy (Or.inl (Or.inr (hit p.cg y hh)))
    have hh : G.bump i (p.h y) = 0 := by
      by_contra h
      exact hy (Or.inr (hit p.ch y h))
    cases k <;> simp only [pt, influence_wave hs h0, influence_wave hs hg,
      influence_wave hs hh, influence_tensor hs hg, influence_tensor hs hh, sub_self]
  have hu := henv hr hG p z hz
  have hu' := henv hr hG p z' hz'
  unfold obs
  rw [← integral_sub (hu.int k) (hu'.int k),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  have hb (y : E d) (_ : y ∈ S) : ‖pt p k G z y - pt p k G z' y‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hu.ps k y) (hu'.ps k y))
  apply (norm_setIntegral_le_of_norm_le_const hS.measure_lt_top hb).trans
  apply (mul_le_mul_of_nonneg_left (influence_disks b (p.g.symm b) (p.h.symm b) hR) hB.le).trans
  have he : ((wh n ^ 8)⁻¹)^(2*d) = (wh n ^ (16*d))⁻¹ := by
    rw [inv_pow, ← pow_mul, show 8 * (2*d) = 16*d by omega]
  unfold R
  rw [← mul_assoc (C+1) L _, mul_pow, he]
  exact le_of_eq (by ring)

end HTFamily
