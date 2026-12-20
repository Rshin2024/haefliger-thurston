import Pair.PActorInterface
import Disproof.SQuant

/-! Finitely many actual templates suffice on a fixed bounded feature region. -/
namespace HTPair.P
open Metric

theorem feature_net (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (C R ε : ℝ) (hC : 1 ≤ C) (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ S : Finset (Template X C), ∀ H : Template X C, ∃ H' ∈ S,
      ∀ z, ‖z‖ ≤ R → |H.val z - H'.val z| ≤ ε := by
  classical
  let := FiniteDimensional.proper ℝ X
  let δ := min (ε / 3) (1 / R)
  have hr := zero_lt_one.trans_le hR
  have hd : 0 < δ := lt_min (by positivity) (div_pos zero_lt_one hr)
  have hu : δ ≤ 1 := (min_le_right _ _).trans ((div_le_one hr).mpr hR)
  have hc := zero_lt_one.trans_le hC
  obtain ⟨m, _, _, q, hq⟩ := HTNegative.probe_quant hC hd hu
  obtain ⟨sites, _, hfin, cover⟩ :=
    (isCompact_closedBall (0 : X) R).finite_cover_balls (div_pos hd hc)
  let _ := hfin.fintype
  let code : Template X C → sites → Fin m := fun H j => q (H.val j.val)
  let codes := Set.range code
  have rep (i : codes) : ∃ H, code H = i.val := i.property
  choose pick hpick using rep
  refine ⟨Finset.univ.image pick, ?_⟩
  intro H
  let i : codes := ⟨code H, H, rfl⟩
  refine ⟨pick i, Finset.mem_image_of_mem pick (Finset.mem_univ i), ?_⟩
  intro z hz
  obtain ⟨w, hw, hdw⟩ := Set.mem_iUnion₂.mp (cover (mem_closedBall_zero_iff.mpr hz))
  have near : C * dist z w ≤ δ := (le_div_iff₀' hc).mp (mem_ball.mp hdw).le
  have eq : code H = code (pick i) := (hpick i).symm
  have mid := hq _ _ (H.property.1 w) ((pick i).property.1 w) (congrFun eq ⟨w, hw⟩)
  have left := (H.property.2 z w).trans near
  have right := ((pick i).property.2 z w).trans near
  rw [abs_sub_comm] at right
  exact (abs_sub_le _ (H.val w) _).trans
    ((add_le_add left ((abs_sub_le _ ((pick i).val w) _).trans (add_le_add mid right))).trans
      (by linarith [show δ ≤ ε / 3 from min_le_left _ _]))

theorem feature_mask_net (d : Shape) (J : ℕ) (C R ε : ℝ) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (he : 0 < ε) :
    ∃ S : Finset (Template (Features d J) C), ∀ H : Template (Features d J) C, ∃ H' ∈ S,
      ∀ z, ‖z.2‖ ≤ R → |H.val z - H'.val z| ≤ ε := by
  classical
  let := FiniteDimensional.proper ℝ (OldFeatures d J)
  have hK := (isCompact_univ (X := Freq d)).prod (isCompact_closedBall (0 : OldFeatures d J) R)
  let δ := min (ε / 3) (1 / R)
  have hr := zero_lt_one.trans_le hR
  have hd : 0 < δ := lt_min (by positivity) (div_pos zero_lt_one hr)
  have hu : δ ≤ 1 := (min_le_right _ _).trans ((div_le_one hr).mpr hR)
  have hc := zero_lt_one.trans_le hC
  obtain ⟨m, _, _, q, hq⟩ := HTNegative.probe_quant hC hd hu
  obtain ⟨sites, _, hfin, cover⟩ :=
    hK.finite_cover_balls (div_pos hd hc)
  let _ := hfin.fintype
  let code : Template (Features d J) C → sites → Fin m := fun H j => q (H.val j.val)
  let codes := Set.range code
  have rep (i : codes) : ∃ H, code H = i.val := i.property
  choose pick hpick using rep
  refine ⟨Finset.univ.image pick, ?_⟩
  intro H
  let i : codes := ⟨code H, H, rfl⟩
  refine ⟨pick i, Finset.mem_image_of_mem pick (Finset.mem_univ i), ?_⟩
  intro z hz
  obtain ⟨w, hw, hdw⟩ := Set.mem_iUnion₂.mp (cover ⟨Set.mem_univ _, mem_closedBall_zero_iff.mpr hz⟩)
  have near : C * dist z w ≤ δ := (le_div_iff₀' hc).mp (mem_ball.mp hdw).le
  have eq : code H = code (pick i) := (hpick i).symm
  have mid := hq _ _ (H.property.1 w) ((pick i).property.1 w) (congrFun eq ⟨w, hw⟩)
  have left := (H.property.2 z w).trans near
  have right := ((pick i).property.2 z w).trans near
  rw [abs_sub_comm] at right
  exact (abs_sub_le _ (H.val w) _).trans
    ((add_le_add left ((abs_sub_le _ ((pick i).val w) _).trans (add_le_add mid right))).trans
      (by linarith [show δ ≤ ε / 3 from min_le_left _ _]))

end HTPair.P
