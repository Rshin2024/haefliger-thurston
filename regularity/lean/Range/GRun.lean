import Range.GData
import Range.GStar

/-!
# Injectivity of the center motion on the disjoint closed balls

On the initial segment we stay inside each original image. Later the
separation of the moving centers controls distinct balls. Within one ball
the interpolation is injective, including the final pure homothety.
-/
noncomputable section
namespace HTRange.Geo.Motion
open FiniteTransport Metric

variable {n h m r : ℕ} {K : Set (E n)} {F : Field r h K} {P : Pieces m K}
  {D : Collar F P} (B : Motion D)

private lemma regular_one (F : Field r h K) (hr : 1 ≤ r) (t : Δ h) :
    ContDiff ℝ 1 (F.f t) :=
  (F.jets.regular t).of_le (by exact_mod_cast hr)

private lemma lam_pos (D : Collar F P) (t : Δ h) (i : Fin m) : 0 < D.lam t i :=
  (mul_pos (by norm_num : (0:ℝ) < 4) D.pos).trans (D.lower t i)

private lemma initial_image (hr : 1 ≤ r) (t : Δ h) (hv : B.v t = 0)
    (i : Fin m) (x : E n) (hx : x ∈ closedBall (P.c i) (P.R i)) :
    B.run i t x ∈ F.f t '' closedBall (P.c i) (P.R i) := by
  have ht := B.core t (by rw [hv]; exact zero_lt_one)
  rw [run, B.zero t hv i, hv, sub_zero, one_smul, zero_smul, add_zero]
  exact shrink_image (D.bound t ht i) (regular_one F hr t) (D.lower t i) D.pos.le
    (P.pos i) x hx (B.s t) ⟨(B.hs t).1.le,(B.hs t).2⟩

private lemma run_radius (hr : 1 ≤ r) (t : Δ h)
    (i : Fin m) (x : E n) (hx : x ∈ closedBall (P.c i) (P.R i)) :
    dist (B.run i t x) (B.b t i) ≤ B.s t * ((D.lam t i + D.η)*P.R i) := by
  rw [dist_eq_norm, run, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (B.hs t).1.le]
  apply mul_le_mul_of_nonneg_left _ (B.hs t).1.le
  rcases (B.hv t).2.eq_or_lt with hv | hv
  · rw [hv, sub_self, zero_smul, zero_add, one_smul, norm_smul,
      Real.norm_of_nonneg (lam_pos D t i).le]
    rw [mem_closedBall, dist_eq_norm] at hx
    exact mul_le_mul (le_add_of_nonneg_right D.pos.le) hx (norm_nonneg _)
      (add_nonneg (lam_pos D t i).le D.pos.le)
  · exact interp_norm (D.bound t (B.core t hv) i) (regular_one F hr t)
      (D.lower t i) D.pos.le (P.pos i) (B.v t) (B.hv t) x hx

private lemma run_single (hr : 1 ≤ r) (t : Δ h) (i : Fin m) :
    Set.InjOn (B.run i t) (closedBall (P.c i) (P.R i)) := by
  intro x hx y hy he
  unfold run at he
  have h := smul_right_injective (E n) (B.hs t).1.ne' (add_left_cancel he)
  rcases (B.hv t).2.eq_or_lt with hv | hv
  · simp only [hv, sub_self, zero_smul, zero_add, one_smul] at h
    have eq := smul_right_injective (E n) (lam_pos D t i).ne' h
    simpa only [sub_add_cancel] using congrArg (fun z => z + P.c i) eq
  · exact interp_inj (D.bound t (B.core t hv) i) (regular_one F hr t) (D.lower t i)
      D.pos.le (P.pos i) (B.v t) (B.hv t) hx hy h

theorem run_inj (hr : 1 ≤ r) (t : Δ h) (i j : Fin m) (x y : E n)
    (hx : x ∈ closedBall (P.c i) (P.R i)) (hy : y ∈ closedBall (P.c j) (P.R j))
    (he : B.run i t x = B.run j t y) : x = y := by
  by_cases hij : i = j
  · subst j
    exact B.run_single hr t i hx hy he
  exfalso
  rcases (B.hv t).1.eq_or_lt with hv | hv
  · have ht := B.core t (by rw [← hv]; exact zero_lt_one)
    obtain ⟨x',hx',ex⟩ := B.initial_image hr t hv.symm i x hx
    obtain ⟨y',hy',ey⟩ := B.initial_image hr t hv.symm j y hy
    have eq := D.inj t ht (Set.mem_iUnion.mpr ⟨i,hx'⟩)
      (Set.mem_iUnion.mpr ⟨j,hy'⟩) (ex.trans (he.trans ey.symm))
    exact Set.disjoint_left.mp (P.sep hij) (eq ▸ hx') hy'
  · apply (B.sep t hv i j hij).not_ge
    refine (dist_triangle (B.b t i) (B.run i t x) (B.b t j)).trans ?_
    rw [dist_comm (B.b t i)]
    exact add_le_add (B.run_radius hr t i x hx) (he.symm ▸ B.run_radius hr t j y hy)

end HTRange.Geo.Motion
