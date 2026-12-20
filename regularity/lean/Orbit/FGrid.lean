import Orbit.FThreshold
import Orbit.FRealize
import Orbit.FCells
import Orbit.FSquare

/-! # Uniform colored grids and diffeomorphisms in any admissible dimension

The cell geometry, amplitude and positive mass are chosen before the error
tolerance. At each point the cell of the moving term fixes its sole color.
-/
noncomputable section
namespace HTOrbit.F
open Metric Filter
open scoped Topology

theorem grid_exists {d : Shape} : GridExists d := by
  intro x r δ hr hd
  obtain ⟨β, B, hβ, hB, build⟩ := cells_exists x r hr
  obtain ⟨a, ha, hK, hs, hc, hδ⟩ := amplitude d hB hd
  let L := max (‖x‖ + r) (max B (2 * β))
  have hR : ‖x‖ + r ≤ L := le_max_left _ _
  have hBL : B ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hβL : 2 * β ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL := hB.trans hBL
  obtain ⟨c, hcpos, hmass⟩ := mass_lower (d := d) β hβ
  refine ⟨min β c, a, L, lt_min hβ hcpos, ha, hL, ?_⟩
  intro ε he
  obtain ⟨τ, ht, hlog⟩ := patch_approx d (jetCap d B a) ε hK he
  filter_upwards [thresholds (jetCap d B a) ht (half_pos he)] with n hn
  obtain ⟨G, hG, h⟩ := build a n
  rw [← hG] at ha hs hc hδ hlog hn ⊢
  refine ⟨G, h.data_of_le hBL hβL (min_le_left _ _),
    (min_le_right _ _).trans (hmass (h.data hBL hβL)), ?_⟩

  intro z hz
  have hp := h.patch hB ha.le ht (half_pos he) hn.1 hn.2 z hz
  have hex (i : Fin d.p) := make_perm h i z (hp i) hs hc hδ hL hR
  let f := fun i => Classical.choose (hex i)
  have hf := fun i => Classical.choose_spec (hex i)
  have hval (i : Fin d.p) (y : E d) : f i y = y + vector G z i y := (hf i).1 y
  refine ⟨f, ⟨fun i => ⟨(hf i).2.1, (hf i).2.2.1⟩, ?_⟩,
    fun i => (hf i).2.2.2, fun i y => hlog _ _ (f i) y (hval i) (hp i y)⟩
  intro i j hij y
  rcases h.vector_pair z y hij with hy | hy
  · exact Or.inl (by rw [hval i y, hy, add_zero])
  · exact Or.inr (by rw [hval j y, hy, add_zero])

#print axioms grid_exists
end HTOrbit.F
