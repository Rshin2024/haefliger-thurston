import Peak.PBlockDefs

/-! The three scalar observations are coordinates of one continuous map
on a compact ball of block pairs. -/
namespace Peak.P
open Metric Filter

private def scalars (d : Shape) (u : Block d × Block d) : ℝ × ℝ × ℝ :=
  (dot u.1.1 u.2.1, u.1.2.1, u.1.2.2)

private theorem scalars_cont (d : Shape) : Continuous (scalars d) := by
  unfold scalars
  refine Continuous.prodMk ?_ (continuous_fst.snd.fst.prodMk continuous_fst.snd.snd)
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst.fst).mul
    ((continuous_apply i).comp continuous_snd.fst)

theorem envelope (d : Shape) (hb : BlockBound d) : Envelope d := by
  intro a C ha hC
  obtain ⟨K, _, bound⟩ := hb a C ha hC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Block d × Block d) K).exists_bound_of_continuousOn
    (scalars_cont d).continuousOn
  refine ⟨max 1 M, le_max_left .., ?_⟩
  intro n J G x r β L hG p k z hz y
  constructor
  · have pair (i j : Fin d.p) := hM (block G z i p.g p.W y, block G z j p.h p.V y)
      (mem_closedBall_zero_iff.mpr (by
        rw [Prod.norm_mk, max_le_iff]
        exact ⟨(bound hG p.cg p.cW hz i y).1, (bound hG p.ch p.cV hz j y).1⟩))
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at pair
    refine le_trans ?_ (le_max_right _ _)
    cases k with
    | gram i j => exact (pair i j).1
    | first => exact (pair 0 0).2.1
    | second i => exact (pair i 0).2.2
  · intro hy
    have off (i : Fin d.p) := (bound hG p.cg p.cW hz i y).2 hy
    cases k with
    | gram i j =>
      change dot (block G z i p.g p.W y).1 (G.probe z j p.h p.V y) = 0
      rw [off i]
      simp [dot]
    | first => exact congrArg (fun u : Block d => u.2.1) (off 0)
    | second i => exact congrArg (fun u : Block d => u.2.2) (off i)

theorem point_close (d : Shape) (hb : BlockBound d) (hc : BlockClose d) : PointClose d := by
  intro x r β a L C J ε hr hβ ha hL hC he
  obtain ⟨K, _, bound⟩ := hb a C ha hC
  obtain ⟨η, hη, step⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall (0 : Block d × Block d) K).uniformContinuousOn_of_continuous
      (scalars_cont d).continuousOn) ε he
  obtain ⟨δ, hδ, closeBlock⟩ := hc x r β a L C J η hr hβ ha hL hC hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [closeBlock] with n closeAt
  intro G hG z hz p q hpq k y hy
  have mem (u : ProbeCfg G C J) (i j : Fin d.p) :
      (block G z i u.g u.W y, block G z j u.h u.V y) ∈ closedBall (0 : Block d × Block d) K := by
    rw [mem_closedBall_zero_iff, Prod.norm_mk, max_le_iff]
    exact ⟨(bound hG u.cg u.cW hz i y).1, (bound hG u.ch u.cV hz j y).1⟩
  have pair (i j : Fin d.p) := step _ (mem p i j) _ (mem q i j) (by
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨closeAt hG p.cg q.cg p.cW q.cW hpq.1 hpq.2.2.1 hz i y hy,
      closeAt hG p.ch q.ch p.cV q.cV hpq.2.1 hpq.2.2.2 hz j y hy⟩)
  simp only [Prod.dist_eq, max_le_iff, Real.dist_eq] at pair
  cases k with
  | gram i j => exact (pair i j).1
  | first => exact (pair 0 0).2.1
  | second i => exact (pair i 0).2.2

end Peak.P
