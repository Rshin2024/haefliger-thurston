import FactorLayer

/-!
# The full sum of lower terms under endpoint bounds

The resulting hypothesis is on the actual lower jet data of the
displacements, not on their products or a chain-rule estimate.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open MeasureTheory Set Metric Coordinates Partitions
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}
  {B K : Set (Space I)} {r : ℕ} {M J : ℝ}

omit [DecidableEq I] in
lemma Atlas.rho_compact (a : Atlas (Space I)) (i : Fin a.m) : HasCompactSupport (a.ρ i) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space I) 2)
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  by_contra hn
  rcases a.supp i (subset_tsupport _ hn) with ⟨_,h⟩ | ⟨_,_,h⟩ <;> linarith

namespace Data
variable (b : Data a δ η ε g)

/-- Both cutoff displacements and the inner map have the required
uniform low and high bounds. -/
def LayerBounds (B K : Set (Space I)) (r : ℕ) (M J H : ℝ) : Prop :=
  total μ (r-1) g ≤ H ∧ ∀ i : Fin a.m,
    ∃ (u : Space I → Space I) (A : ℝ),
      Controls μ B K r M J A H (a.ψ i.val • g) u (b.T i) ∧
      Controls μ B K r M J A H (a.ρ i • g) u (b.T i)

lemma imp_exact (hr : 1 < r) (i : Fin a.m) (x : Space I) :
    b.impArray r i x = cutArray (a.ψ i.val) g (b.T i) r x +
      errorArray (a.ψ i.val • g) (b.T i) r x := by
  apply PiLp.ext
  intro t
  have he : ⇑(b.Q i.castSucc) = id + a.ψ i.val • g := funext (b.value i.castSucc)
  change b.implicitLower i x (axes t) = _
  rw [implicitLower,he,err_identity hr ((a.ψ_contDiff _).smul b.smooth) (b.T_smooth i).1]
  rfl

lemma exp_exact (r : ℕ) (i : Fin a.m) (x : Space I) :
    b.expArray r i x = cutArray (a.ρ i) g (b.T i) r x +
      errorArray (a.ρ i • g) (b.T i) r x := rfl

lemma imp_integrable (hr : 1 < r) (i : Fin a.m) :
    Integrable (fun x => ‖b.impArray r i x‖^2) μ := by
  apply square_integrable (b.imp_continuous ..)
  apply HasCompactSupport.intro b.region_compact
  intro x hx
  exact PiLp.ext fun _ => b.implicit_vanish hr hx i _

lemma exp_integrable (hr : 1 < r) (i : Fin a.m) :
    Integrable (fun x => ‖b.expArray r i x‖^2) μ := by
  apply square_integrable (b.exp_continuous ..)
  apply HasCompactSupport.intro b.region_compact
  intro x hx
  exact PiLp.ext fun _ => b.explicit_vanish hr hx i _

theorem lower_bound (a : Atlas (Space I)) (hB : IsCompact B) (hK : IsCompact K)
    (hr : 3 < r) (hM : 1 ≤ M) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ η ε : ℝ} {g : Space I → Space I}
      (b : Data a δ η ε g) {H : ℝ}, b.LayerBounds μ B K r M J H →
      size μ (b.lower r) ≤ C*H := by
  choose c hc hc' using fun i : Fin a.m => layer_bound μ (a.ψ_contDiff i.val)
    (a.ψ_compact i.val) hB hK hr hM hJ
  choose d hd hd' using fun i : Fin a.m => layer_bound μ (a.smooth i)
    (a.rho_compact i) hB hK hr hM hJ
  let s := fun _ : Fin a.m => (2:ℝ)^a.m * 2
  let L := ∑ i, s i ^ 2
  let D := ∑ i, 2*(c i + d i)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by norm_num) (add_nonneg (hc i) (hd i))
  refine ⟨Real.sqrt (L*D),Real.sqrt_nonneg _,?_⟩
  intro δ η ε g b H h
  have hH := (total_nn ..).trans h.1
  have hr' : 1 < r := by omega
  have hg : HasCompactSupport g := HasCompactSupport.intro
    (isCompact_closedBall (0:Space I) (1+δ/8)) (fun x hx => b.support x (by simpa using hx))
  let u := fun i x => ‖b.impArray r i x‖ + ‖b.expArray r i x‖
  have hi (i : Fin a.m) : Integrable (fun x => u i x ^ 2) μ := by
    have hcu : Continuous (u i) :=
      (b.imp_continuous r i).norm.add (b.exp_continuous r i).norm
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    apply HasCompactSupport.intro b.region_compact
    intro x hx
    have hi : b.impArray r i x = 0 := PiLp.ext fun _ => b.implicit_vanish hr' hx i _
    have he : b.expArray r i x = 0 := PiLp.ext fun _ => b.explicit_vanish hr' hx i _
    simp [u,hi,he]
  have hu (i : Fin a.m) : (∫ x, u i x ^ 2 ∂μ) ≤ 2*(c i + d i) * H^2 := by
    obtain ⟨_,_,himp,hexp⟩ := h.2 i
    have h1 := hc' i b.smooth hg h.1 himp
    have h2 := hd' i b.smooth hg h.1 hexp
    simp_rw [← b.imp_exact hr' i] at h1
    simp_rw [← b.exp_exact r i] at h2
    have h3 := binary_sq (u := fun x => ‖b.impArray r i x‖)
      (v := fun x => ‖b.expArray r i x‖) (w := u i) (a := 1) (b := 1)
      (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
      (b.imp_integrable μ hr' i) (b.exp_integrable μ hr' i)
      (fun x => by rw [one_mul,one_mul])
    linarith only [h1,h2,h3]
  have he (x : Space I) : b.lower r x ≤ ∑ i, s i * u i x := by
    unfold lower s u
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => (mul_assoc ..).symm.le
  have hh := lincomb_sq _ _ s u (b.lower_nn r) (fun i _ => hi i) he
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hh.trans ?_⟩
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hL hD),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  unfold D
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hu i

end Data
end HaefligerThurston.Factor.Geometry
