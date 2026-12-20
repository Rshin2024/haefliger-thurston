import Orbit.WGram
import Orbit.WApprox
import Orbit.WAxis
import Orbit.WChoose
import Orbit.FGrid
import Orbit.STone
import Orbit.PSelect
import Orbit.MData

/-! # Simultaneous scalar estimates and the disjoint diffeomorphism witnesses -/
noncomputable section
namespace HTOrbit
open Filter

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

def WSeq.analytic (S : WSeq x r δ β a L) (hL : 1 ≤ L) : WAnalytic x r β a L where
  N := S.N
  hN := S.hN
  npos := S.npos
  G := S.G
  data := S.data
  mass m := (S.grid m).mass
  z := S.z
  valid := S.valid
  f := S.f
  unif i := ⟨L,hL,fun m => S.ctrl_f m i⟩
  approx := S.axis_approx
  regular := S.read_signal
  weak i g W w hg hW hw := approx_weak (W := W) S.data S.valid i hg hW hw
    (fun _ _ V hv => S.weak_close g hg V hv i w hw)
  gram i j g h W V hg hh hW hV :=
    approx_gram (g := g) (h := h) (W := W) (V := V) S.data S.valid i j hg hh hW hV
    (fun _ _ _ _ _ _ hf hf' => S.gram_form hL hg hh hf hf' i j)

/-- The compact-mark construction applies to every cofinal reindexing of the
same selected tones. No new sample depends on the given actor group. -/
theorem generator_of_trial (ht : ∀ {x : E d} {r β a L : ℝ} (S : WAnalytic x r β a L),
    0 < β → 0 < a → 1 ≤ L → Trial S.f) : M.Produces d Experiment := by
  intro x r δ hr hδ
  obtain ⟨β,a,L,hβ,ha,hL,⟨S⟩⟩ := WSeq.chooseSeq F.grid_exists (tone_exists d)
    (P.selection d) x r δ hr hδ
  exact ⟨S.f,fun i => ⟨L,hL,fun m => S.ctrl_f m i⟩,
    fun i m => (S.fits m).1 i, fun i j hij m => (S.fits m).2 i j hij,
    fun σ hσ => ht ((S.subseq σ hσ).analytic hL) hβ ha hL⟩

end HTOrbit
