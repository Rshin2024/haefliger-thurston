import Peak.WTrial
import Peak.STone
import Peak.PSelect
import Peak.FGrid
import Peak.MData

/-! # Finite tests for all positive orders with 2d ≤ n ≤ pd

The witnesses are chosen before any of the finite test families. They
keep the same control and the same tests along every cofinal reindexing. -/
namespace Peak

theorem generator {d : Shape} : M.Produces d Experiment := by
  intro x r δ hr hδ
  obtain ⟨β,a,L,hβ,ha,hL,⟨S⟩⟩ := WSeq.chooseSeq F.grid_exists (tone_exists d)
    (P.selection d) x r δ hr hδ
  exact ⟨S.f,fun i => ⟨L,hL,fun m => S.ctrl_f m i⟩,
    fun i m => (S.fits m).1 i,fun i j hij m => (S.fits m).2 i j hij,
    S.experiment hβ ha hL⟩

end Peak
