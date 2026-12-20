import Range.QInput
import FirstOrder.ASim
import FiniteCritical.Pack

/-! # The exact cost of each chart at finite order -/
noncomputable section
namespace HTRange.Grid
open Critical Shift Component FiniteTransport Metric Equiv
open scoped ContDiff

variable {p n d B r k : ℕ}

theorem rad_pos (g : Grid p n d B) (a : Addr p) : 0 < g.rad a := pow_pos g.pos _

def sim (g : Grid p n d B) (a : Addr p) : Perm (E n) :=
  HTFirst.A.sim (g.center a) (g.rad a) (g.rad_pos a)

theorem sim_apply (g : Grid p n d B) (a : Addr p) (x : E n) :
    g.sim a x = g.chart a x := rfl

theorem sim_smooth (g : Grid p n d B) (a : Addr p) :
    ContDiff ℝ r (g.sim a : E n → E n) :=
  contDiff_const.add (contDiff_id.const_smul _)

theorem inv_smooth (g : Grid p n d B) (a : Addr p) :
    ContDiff ℝ r ((g.sim a).symm : E n → E n) := by
  change ContDiff ℝ r (fun x : E n => (g.rad a)⁻¹ • (x - g.center a))
  exact (contDiff_id.sub contDiff_const).const_smul _

theorem chart_mem (g : Grid p n d B) (a : Addr p) (x : E n) :
    g.chart a x ∈ g.slot a ↔ ‖x‖ ≤ 1 := by
  rw [slot,chart,mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (g.rad_pos a).le]
  exact (mul_le_iff_le_one_right (g.rad_pos a))

def inside (g : Grid p n d B) (a : Addr p) (f : Perm (E n)) :=
  g.sim a * f * (g.sim a)⁻¹

theorem read_inside (g : Grid p n d B) (a : Addr p) (f : Perm (E n)) (x : E n) :
    g.inside a f (g.chart a x) = g.chart a (f x) := by
  change g.sim a (f ((g.sim a).symm (g.sim a x))) = g.sim a (f x)
  rw [Equiv.symm_apply_apply]

theorem inside_supported (g : Grid p n d B) (a : Addr p) {f : Perm (E n)}
    (hf : Supported (closedBall 0 1) f) : Supported (g.slot a) (g.inside a f) := by
  intro y hy
  obtain ⟨x,rfl⟩ := (g.sim a).surjective y
  change g.inside a f (g.chart a x) = g.chart a x
  rw [g.read_inside,hf x]
  intro hx
  exact hy ((g.chart_mem a x).mpr (mem_closedBall_zero_iff.mp hx))

theorem inside_family (g : Grid p n d B) (a : Addr p)
    {u : XObj n r Set.univ k} {ε : ℝ} (hu : SizeX ε u) :
    Family r (fun t => g.inside a (u.val.val t)) := by
  obtain ⟨R,hR⟩ := (isCompact_closedBall (g.center a) (g.rad a)).isBounded.subset_closedBall
    (0 : E n)
  have h := u.val.regular
  refine ⟨⟨R,fun t => (g.inside_supported a (hu.support t)).mono hR⟩,
    (Jets.const (g.sim_smooth a)).comp (h.jets.comp (Jets.const (g.inv_smooth a))),?_⟩
  intro t
  exact (g.sim_smooth a).comp ((h.back t).comp (g.inv_smooth a))

theorem inside_disp (g : Grid p n d B) (a : Addr p) (f : Perm (E n)) :
    Pack.disp (g.inside a f) =
      g.rad a • (fun y => Pack.disp f ((g.rad a)⁻¹ • (y-g.center a))) := by
  funext y
  obtain ⟨x,rfl⟩ := (g.sim a).surjective y
  rw [g.sim_apply,Pack.disp,Pi.sub_apply,id_eq,g.read_inside,Pi.smul_apply,
    chart,chart,add_sub_cancel_left,inv_smul_smul₀ (g.rad_pos a).ne',
    Pack.disp,Pi.sub_apply,id_eq,smul_sub]
  abel

theorem inside_jet (g : Grid p n d B) (a : Addr p) (f : Perm (E n))
    {j : ℕ} (hf : ContDiff ℝ j (f : E n → E n)) (x : E n) :
    ‖iteratedFDeriv ℝ j (Pack.disp (g.inside a f)) x‖ =
    g.rad a * (((g.rad a)⁻¹)^j *
      ‖iteratedFDeriv ℝ j (Pack.disp f) ((g.rad a)⁻¹ • (x-g.center a))‖) := by
  have h : ContDiff ℝ j (Pack.disp f) := hf.sub contDiff_id
  have u : ContDiff ℝ j (fun y : E n => Pack.disp f ((g.rad a)⁻¹ • (y-g.center a))) :=
    h.comp ((contDiff_id.sub contDiff_const).const_smul _)
  rw [g.inside_disp, iteratedFDeriv_const_smul_apply u.contDiffAt,
    iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=fun y => Pack.disp f ((g.rad a)⁻¹ • y)) j
      (g.center a) x,
    iteratedFDeriv_comp_const_smul _ h, norm_smul, norm_smul,
    Real.norm_of_nonneg (g.rad_pos a).le,
    Real.norm_of_nonneg (pow_pos (inv_pos.mpr (g.rad_pos a)) _).le]

theorem inside_size (g : Grid p n (r-1) B) (a : Addr p) {C : ℝ} (hr : 1 ≤ r)
    (hB : 2 ≤ B) {u : XObj n r Set.univ k} (hu : SizeX (C / (B:ℝ)^a.1) u) (t : Δ k) :
    Pack.Size r ((|C| * (B:ℝ)) * (1/2:ℝ)^(a.1+1))
      (Pack.disp (g.inside a (u.val.val t))) := by
  have hbp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have he : (B:ℝ)⁻¹ / g.q^(r-1) = 1/2 := by
    rw [div_eq_mul_inv, ← mul_inv, g.rate, one_div]
  have size : C / (B:ℝ)^a.1 ≤ (|C| * (B:ℝ)) * ((B:ℝ)⁻¹)^(a.1+1) := by
    apply le_trans (div_le_div_of_nonneg_right (le_abs_self C) (pow_nonneg hbp.le a.1))
    rw [pow_succ, inv_pow]
    exact le_of_eq (by field_simp)
  intro j hj x
  rw [g.inside_jet a _ (Critical.Calculus.lower (u.val.regular.jets.regular t) hj)]
  have bound := Critical.Pack.scale_le g.pos g.small.le hr (inv_pos.mpr hbp).le
    (show 0 ≤ |C| * (B:ℝ) by positivity) hj (a.1+1)
  rw [he] at bound
  refine le_trans ?_ bound
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((hu.jet t j hj _).trans size)
       (pow_nonneg (inv_pos.mpr (g.rad_pos a)).le _)) (g.rad_pos a).le

end HTRange.Grid
