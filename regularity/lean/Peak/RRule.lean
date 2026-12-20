import Peak.RTransport
import Peak.RWeak
import Peak.RLower

/-! Weak tests and the logarithmic derivative rule for arbitrary valid
tones on a grid. The masks may vary with the band, the scale, and the actor
data. Their only analytic cost here is the bound in Slow. -/
noncomputable section
namespace Peak
open Filter MeasureTheory
open scoped Topology ContDiff

variable {d : Shape} {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
  {z : ∀ m, Cell d (N m) → Tone d} {W : ℕ → Weight d}
  {x : E d} {r β μ L : ℝ}

theorem r_rule (hL : 1 ≤ L) (hN : Tendsto N atTop atTop)
    (hG : ∀ m, GridData x r β μ L (G m))
    (hz : ∀ m t, Valid (N m) (z m t)) (hW : Slow N W)
    (i : Fin d.p) {g a h : Maps d} {w : Weight d}
    (ha : uniformD a) (hw : lip w) (hg : uniformD g) (hh : uniformD h) :
    Tendsto (fun m => observe (g*h) (batchP N G z W i a) w m -
      observe h (batchP N G z W i a) w m -
      observe g (batchP N G z W i (a*h⁻¹)) (shift h w) m) atTop (𝓝 0) := by
  have hlow := r_lower (batchP N G z W i a) g h w hg hh hw
    (r_probe_good ha hG hz hW i)
    (fun v hv l => r_weak hL hN hG hz hW i a v l ha hv)
  have htop := r_transport hL hN hG hz hW i ha hw hg hh
  simpa only [sub_add_sub_cancel, add_zero] using hlow.add htop

theorem probeRule {d : Shape} : ProbeRule d := by
  intro N G z W x r β μ L hL hN hG hz hw
  refine ⟨fun i _ hb => r_probe_good hb hG hz hw i, r_weak hL hN hG hz hw, ?_⟩
  intro i g a hg ha
  have h := r_rule hL hN hG hz hw i uniformD_one lip.one hg ha
  rw [one_mul, show shift a 1 = 1 from rfl] at h
  exact h

#print axioms probeRule

end Peak
