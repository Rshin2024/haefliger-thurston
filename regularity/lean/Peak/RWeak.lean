import Peak.RTerms
import Peak.RCoordinate
import Peak.WRInterface

/-! Weak convergence follows from the same directional estimate as
transport. For each coordinate, take the primitive to be a different
coordinate projection. Summing against the dual phase recovers one. -/
noncomputable section
namespace Peak
open Filter MeasureTheory
open scoped Topology ContDiff

variable {d : Shape} {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
  {z : ∀ m, Cell d (N m) → Tone d} {W : ℕ → Weight d}
  {x : E d} {r β μ L : ℝ}

theorem r_weak (hL : 1 ≤ L) (hN : Tendsto N atTop atTop)
    (hG : ∀ m, GridData x r β μ L (G m))
    (hz : ∀ m t, Valid (N m) (z m t)) (hW : Slow N W)
    (i : Fin d.p) (b : Maps d) (w : Weight d) (l : Ind d) (hb : uniformD b) (hw : lip w) :
    Tendsto (fun m => ∫ x, w m x * batchP N G z W i b m x l) atTop (𝓝 0) := by
  choose j f hf hfM hj hk using (fun k : I d => r_coord k)
  let v : Weight d := fun m y => w m y * jac (b m) y * μ
  have hv : lip v := by
    simpa [v] using (r_shift_lip μ hw hb uniformD_one)
  let idx : I d → CurlIndex d := fun k => (l,0,k)
  have h := r_sum hL hN hG hz hW i hb uniformD_one hb hv idx j id
    (fun _ k => f k) zero_le_one (fun _ => hf) (fun _ => hfM)
  apply h.congr
  intro m
  apply integral_congr_ae
  filter_upwards with y
  unfold batchP Grid.probe
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  let q := rQ (b m) (z m t).θ y
  let R := rR (b m) (z m t).θ y
  have hq : ∑ k : I d, R k * q k = 1 :=
    r_unit_sum q R (r_inner_R hb m (hz m t).unit y)
  let C := w m y * jac (b m) y * ((G m).amp * (G m).bump t (b m y) *
    W m (z m t).band (b m y) * (z m t).eval i (b m y) * power R l)
  calc
    _ = ∑ k : I d, C * (R k * q k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change rBlock (f k) (b m) (b m) 1 (v m) ((G m).bump t) (z m t) (W m) i
        (idx k) (j k) k y = _
      rw [rBlock, rTerm, rWeight_id, hj, hk]
      simp only [v, C, idx, q, R, (hG m).amp]
      ring
    _ = C := by rw [← Finset.mul_sum, hq, mul_one]

end Peak
