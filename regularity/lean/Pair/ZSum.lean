import Pair.ZDefs
import Pair.ZAggregate
import Pair.ZMass
import Pair.ZPart

/-! Summing the curl error for slowly varying, frequency-dependent masks. -/

namespace HTPair

open Filter MeasureTheory
open scoped Topology ContDiff

theorem z_sum {d : Shape} {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
    {z : ∀ m, Cell d (N m) → Tone d} {W : ℕ → Mask d}
    {x : E d} {r β amp L : ℝ} {b : Maps d} {f : Weight d} {M : ℝ}
    (hL : 1 ≤ L) (hN : Tendsto N atTop atTop)
    (hG : ∀ m, GridData x r β amp L (G m)) (hz : ∀ m q, Valid (N m) (z m q))
    (hW : ZSlow N W) (hb : uniformD b) (hM : 0 ≤ M)
    (hf : ∀ m, ContDiff ℝ 1 (f m)) (hdf : ∀ m y, ‖fderiv ℝ (f m) y‖ ≤ M)
    (i : Fin d.p) (j k : I d) :
    Tendsto (fun m => ∫ y, ∑ q, zTerm (f m) (b m) (z m q) i
      (fun t => W m (z m q).band t (z m q).q)
      (fun t => (G m).bump q (b m t)) j k y) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc, hcs, hcA, hcD, hmass⟩ := grid_comp_mass hb hL hG
  obtain ⟨B, hB, hw⟩ := hW.bound
  obtain ⟨η, hη, hwL⟩ := hW.lip
  obtain ⟨_, _, hctrl⟩ := hb
  have hC0 := zero_le_one.trans hC
  have hB0 := zero_le_one.trans hB
  let g := fun m (q : Cell d (N m)) (_ : Unit) =>
    zTerm (f m) (b m) (z m q) i (fun t => W m (z m q).band t (z m q).q)
      (fun t => (G m).bump q (b m t)) j k
  have hlim := r_aggregate hN hη (M := 2*M*B*C) (L := 2*M*C)
    (by positivity) (by positivity) hmass g (by
      intro m q _
      exact z_term_bound i j k (hf m) (hdf m) ((hctrl m).1.regular.of_le (by simp))
        hM hB0 hC0 (hz m q) (hc m q) (hcs m q) (hcA m q) (hcD m q)
        (fun t => hw m _ (hz m q).idx t (z m q).q)
        (fun s t => hwL m _ (hz m q).idx s t (z m q).q))
  simpa only [Fintype.sum_unique, g] using hlim

end HTPair
