import Peak.WSecondPoint
import Peak.WFirstMass
import Peak.WSeq
import Peak.RMassGood
import Peak.WPickAvg
import Peak.WIntegrals

/-! The deterministic quadratic bound for one masked test. -/
noncomputable section
namespace Peak.WSeq
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

/-- Once the fixed actor fits the angular window and the quadrature error
fits the positive determinant bin, the mass bound is exact. -/
private theorem second_window (S : WSeq x r δ β a L) (ha : 0 < a)
    {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ} (W : Masks A S.N S.G μ)
    (i : Fin d.p) (l : W.L) (j : ι) (m : ℕ) (hc : ctrl (S.C m) (A j m))
    (he : S.η m ≤ 10 * W.t l j ^ d.p / a)
    (hi : Integrable ((S.G m).meanSecond (S.u m) i (A j m)⁻¹ (W.w l m))) :
    W.t l j ^ (d.p-2) * (∫ y, (S.G m).meanSecond (S.u m) i (A j m)⁻¹ (W.w l m) y) ≤
        cost d a * (S.G m).mass (W.w l m) := by
  rw [← integral_const_mul]
  apply (S.data m).mass_compare hc.inv (r_slow_cont (W.slow l) m) (hi.const_mul _)
  intro y
  apply SecondPoint.point (S.data m) (S.law m) hc.inv ha
    (W.pos l j).le (W.le l j) he i y (fun k => W.nonneg l m k _)
  intro k hk
  rw [hc.jac_inv_apply]
  exact W.small l j m k _ hk

/-- For every fixed bin the finite ensemble's second moment is eventually
bounded by the common packet cost times its masked mass. -/
theorem eventually_mean_second (S : WSeq x r δ β a L) (ha : 0 < a)
    {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ} (W : Masks A S.N S.G μ)
    (i : Fin d.p) (l : W.L) (j : ι) (hj : uniformD (A j)) :
    ∀ᶠ m in atTop, W.t l j ^ (d.p-2) *
        (∫ y, (S.G m).meanSecond (S.u m) i (A j m)⁻¹ (W.w l m) y) ≤
      cost d a * (S.G m).mass (W.w l m) := by
  have ht : 0 < 10 * W.t l j ^ d.p / a :=
    div_pos (mul_pos (by norm_num) (pow_pos (W.pos l j) _)) ha
  filter_upwards [S.pick_ctrl hj, S.hη.eventually (gt_mem_nhds ht)] with m hc he
  exact second_window S ha W i l j m hc (le_of_lt he)
    ((S.data m).meanSecond_integrable (S.law m) hc.inv (r_slow_cont (W.slow l) m) i)

theorem mean_second (S : WSeq x r δ β a L) (ha : 0 < a)
    {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ} (W : Masks A S.N S.G μ)
    (i : Fin d.p) (l : W.L) (j : ι) (hj : uniformD (A j)) :
    Asym (fun m => W.t l j ^ (d.p-2) *
      ∫ y, (S.G m).meanSecond (S.u m) i ((A j m)⁻¹) (W.w l m) y)
      (fun m => cost d a * (S.G m).mass (W.w l m)) := by
  intro ε he
  filter_upwards [S.eventually_mean_second ha W i l j hj] with m hm
  exact hm.trans (le_add_of_nonneg_right he.le)

end Peak.WSeq
