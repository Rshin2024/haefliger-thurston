import Peak.WFirstMass
import Peak.WFirstPoint
import Peak.WSeq
import Peak.WIntegrals
import Peak.RMassGood

/-! # Asymptotic first moment in the identity and small determinant bins -/

noncomputable section
namespace Peak.WSeq
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

private lemma first_window (S : WSeq x r δ β a L) (ha : 0 < a)
    {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ} (W : Masks A S.N S.G μ)
    {e : ι} (he : A e = 1) (l : W.L) (i : ι) (hsmall : i = e ∨ W.t l i < 1)
    (m : ℕ) (hc : ctrl (S.C m) (A i m))
    (hη : S.η m ≤ a / (2*(d.p:ℝ)) * W.t l i ^ d.p) :
    (∫ y, (S.G m).meanFirst (S.u m) (A i m)⁻¹ (W.w l m) y) ≤
      cost d a * (S.G m).mass (W.w l m) * W.t l i := by
  rw [mul_right_comm (cost d a)]
  have hw := r_slow_cont (W.slow l) m
  apply (S.data m).mass_compare hc.inv hw ((S.data m).meanFirst_integrable (S.law m) hc.inv hw)
  intro y
  apply FirstPoint.point (S.data m) (S.law m) hc.inv ha (W.pos l i) (W.le l i) hη y
    (fun k => W.nonneg l m k _) (fun k => W.floor l m k _)
  intro k hk
  rw [hc.jac_inv_apply]
  by_cases hlt : W.t l i < 1
  · exact W.large l i m k _ hk hlt
  have ht : W.t l i = 1 := le_antisymm (W.le l i) (le_of_not_gt hlt)
  have hid : A i m = 1 := by rw [hsmall.resolve_right hlt, he]; rfl
  have hj (z : E d) : jac (1 : D d) z = 1 := by
    change (fderiv ℝ (id : E d → E d) z).det = 1
    rw [fderiv_id]
    exact LinearMap.det_id
  rw [ht, one_pow, hid, hj]
  norm_num

/-- The amplitude and the determinant bin are fixed before the sampling errors
go to zero. Thus beyond a single threshold the desired bound holds exactly. -/
theorem mean_first (S : WSeq x r δ β a L) (ha : 0 < a)
    {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ} (W : Masks A S.N S.G μ)
    {e : ι} (he : A e = 1) (l : W.L) (i : ι) (hi : uniformD (A i))
    (hsmall : i = e ∨ W.t l i < 1) :
    Asym (fun m => ∫ y, (S.G m).meanFirst (S.u m) (A i m)⁻¹ (W.w l m) y)
      (fun m => cost d a * (S.G m).mass (W.w l m) * W.t l i) := by
  obtain ⟨C, _, hc⟩ := hi
  have hp : 0 < (d.p:ℝ) := Nat.cast_pos.mpr (by have := d.hp; omega)
  have ht : 0 < a / (2*(d.p:ℝ)) * W.t l i ^ d.p :=
    mul_pos (div_pos ha (by positivity)) (pow_pos (W.pos l i) _)
  intro ε hε
  filter_upwards [S.hC.eventually (eventually_ge_atTop C), S.hη.eventually (gt_mem_nhds ht)]
    with m hC hη
  have cm : ctrl (S.C m) (A i m) := ⟨(hc m).1.mono hC hC, (hc m).2.mono hC hC⟩
  exact (first_window S ha W he l i hsmall m cm hη.le).trans (le_add_of_nonneg_right hε.le)

end Peak.WSeq
