import Peak.RTerms
import Peak.RChange
import Peak.RMassGood
import Peak.RLowerInt
import Peak.CSignal
import Peak.WRInterface

/-! Under a change of variables the two polarizations pair to one with
the same covector. The difference of the tensor powers telescopes into
directional curls of primitives of the log Jacobian. -/
noncomputable section
namespace Peak
open Filter MeasureTheory
open scoped Topology ContDiff

variable {d : Shape} {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
  {z : ∀ m, Cell d (N m) → Tone d} {W : ℕ → Weight d}
  {x : E d} {r β μ L : ℝ}

theorem r_transport (hL : 1 ≤ L) (hN : Tendsto N atTop atTop)
    (hG : ∀ m, GridData x r β μ L (G m))
    (hz : ∀ m t, Valid (N m) (z m t)) (hW : Slow N W) (i : Fin d.p)
    {g a h : Maps d} {w : Weight d}
    (ha : uniformD a) (hw : lip w) (hg : uniformD g) (hh : uniformD h) :
    Tendsto (fun m => test (fun k => rLead (g k) (h k)) (batchP N G z W i a) w m -
      observe g (batchP N G z W i (a*h⁻¹)) (shift h w) m) atTop (𝓝 0) := by
  have hu : good (batchP N G z W i a) := r_probe_good ha hG hz hW i
  have hv : good (batchP N G z W i (a*h⁻¹)) := r_probe_good (ha.mul hh.inv) hG hz hW i
  obtain ⟨M,hM,hgM,_⟩ := hg.good.2
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  obtain ⟨_,_,ca⟩ := show uniformD a from ha
  obtain ⟨_,_,cg⟩ := show uniformD g from hg
  obtain ⟨_,_,ch⟩ := show uniformD h from hh
  choose f hf he hb using fun m (u : CurlIndex d) =>
    r_jet_form (g m) (cg m).log_regular u.1 u.2.1
  have hfM (m) (u) (y) : ‖fderiv ℝ (f m u) y‖ ≤ (d.n : ℝ) * M :=
    (hb m u y).trans (mul_le_mul_of_nonneg_left (hgM m y) (by positivity))
  have hsum := r_sum hL hN hG hz hW i ha hh (ha.mul hh.inv) (r_shift_lip μ hw ha hh)
    (ι := CurlIndex d) id (fun u => u.1 u.2.1) (fun u => u.2.2)
    f (by positivity : 0 ≤ (d.n : ℝ) * M) hf hfM
  apply hsum.congr
  intro m
  have hs : lip (shift h w) := hw.comp hh.inv
  have hl := r_lead_integrable hg hh hw hu m
  have hr := r_test_integrable hs hv m (hg.good.1 m)
  refine Eq.trans ?_ (r_change (G m) (z m) i (W m) (w := w m)
    (cg m) (ch m) (ca m) hl hr).symm
  apply integral_congr_ae
  filter_upwards with y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have tel := r_tel (form (g m) y) _ _ _ (r_inner_T ha hh m (hz m t).unit y)
    (r_inner_R (ha.mul hh.inv) m (hz m t).unit y)
  simp only [Pi.mul_apply, Pi.inv_apply] at tel
  rw [tel]
  simp only [CurlIndex, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [rBlock, rTerm, rWeight, he, id_eq, Function.update_eq_self,
    Pi.mul_apply, Pi.inv_apply, (hG m).amp]
  ring

end Peak
