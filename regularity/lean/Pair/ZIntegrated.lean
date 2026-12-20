import Pair.ZJet
import Pair.ZSlow
import Pair.ZSplit
import Pair.ZSum

/-! The integrated skew equation for one finite template.
Only a scalar primitive of a single coordinate slice is differentiated. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter
open scoped Topology ContDiff

variable {d : Shape} {x : E d} {r β amp L : ℝ}
    {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)} {z : ∀ m, Cell d (N m) → Tone d}
    {g b : Maps d} {W : ℕ → Mask d}

theorem z_integrated {C : ℝ} {J : ℕ}
    (hL : 1 ≤ L) (hN : Tendsto N atTop atTop)
    (hG : ∀ m, GridData x r β amp L (G m)) (hz : ∀ m q, Valid (N m) (z m q))
    (hg : uniformD g) (hb : uniformD b)
    (hC : 1 ≤ C) (hW : ∀ m, Form (G m) C J (W m))
    (i : Fin d.p) (l : Ind d) (p : Fin d.d) (j : I d) :
    Tendsto (fun m =>
      zObs (G m) (z m) i (g m) (b m) (W m) l j -
      zObs (G m) (z m) i (g m) (b m) (W m) (Function.update l p j) (l p))
      atTop (𝓝 0) := by
  have hs := z_slow hC hL hN hG hW
  obtain ⟨_,M,hM,hn,_⟩ := hg.good
  obtain ⟨_,_,hg'⟩ := hg
  choose f hf hcoord hder using fun m => r_jet_form (g m) (hg' m).log_regular l p
  have hdf (m : ℕ) (y : E d) : ‖fderiv ℝ (f m) y‖ ≤ (d.n : ℝ) * M :=
    (hder m y).trans (mul_le_mul_of_nonneg_left (hn m y) (Nat.cast_nonneg _))
  have hsum := z_sum hL hN hG hz hs hb
    (mul_nonneg (Nat.cast_nonneg d.n) (zero_le_one.trans hM)) hf hdf i (l p) j
  obtain ⟨_,_,hb'⟩ := hb
  have hlim := hsum.const_mul amp
  rw [mul_zero] at hlim
  refine hlim.congr fun m => ?_
  exact (z_split (hG m) (hz m) (hg' m) (hb' m)
    (fun k _ => (hW m).cont (hG m) k) i l p j (hcoord m)).symm

end HTPair
