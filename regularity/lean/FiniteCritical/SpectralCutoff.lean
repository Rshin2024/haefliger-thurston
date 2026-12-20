import FiniteCritical.FactorLocal
import FiniteCritical.RapidCompact
import FiniteCritical.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
A local projective change near the identity extends to a global smooth
diffeomorphism. Both displacements are small through any prescribed finite
order. The chart formula is imposed on the inverse, as used on L².
-/

noncomputable section
open FiniteOrderTools.Rapid
open Set Metric Filter
open scoped Topology ContDiff NNReal

namespace Critical.Spectral

section Jets
variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating a smooth family only in the spatial variables preserves smoothness. -/
theorem family_derivative (u : P → E → F)
    (h : ContDiff ℝ ∞ (fun z : P × E => u z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : P × E => fderiv ℝ (u z.1) z.2) := by
  let f : P × E → F := fun z => u z.1 z.2
  have e : (fun z : P × E => fderiv ℝ (u z.1) z.2) =
      (fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P E)) := by
    funext z
    exact (((h.differentiable (by simp)) z).hasFDerivAt.comp z.2
      (f := fun y => (z.1, y)) (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  rw [e]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem continuous_family_jet_norm (u : P → E → F)
    (h : ContDiff ℝ ∞ (fun z : P × E => u z.1 z.2)) (n : ℕ) :
    Continuous (fun z : P × E => ‖iteratedFDeriv ℝ n (u z.1) z.2‖) := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact h.continuous.norm
  | succ n ih =>
    simp only [← norm_iteratedFDeriv_fderiv]
    exact ih (fun p => fderiv ℝ (u p)) (family_derivative u h)

/-- On a fixed compact support the jet bounds tend uniformly to zero. -/
theorem eventually_size_of_jointly_smooth (u : P → E → F)
    (h : ContDiff ℝ ∞ (fun z : P × E => u z.1 z.2))
    {K : Set E} (hk : IsCompact K) (hs : ∀ p x, x ∉ K → u p x = 0)
    {p : P} (h0 : u p = 0) (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ q in 𝓝 p, Size (u q) n δ := by
  have hit (j : ℕ) : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (u q) x‖ ≤ δ := by
    apply hk.eventually_forall_of_forall_eventually
    intro x _
    have hx := (continuous_family_jet_norm u h j).continuousAt (x := (p,x))
    have hz : ‖iteratedFDeriv ℝ j (u p) x‖ < δ := by simpa [h0] using hd
    exact (hx.eventually (gt_mem_nhds hz)).mono (fun _ he => le_of_lt he)
  have hall : ∀ᶠ q in 𝓝 p, ∀ j ∈ Set.Iic n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (u q) x‖ ≤ δ :=
    (Set.finite_Iic n).eventually_all.mpr fun j _ => hit j
  filter_upwards [hall] with q hq
  intro x j hj
  by_cases hx : x ∈ K
  · exact hq j hj x hx
  · have he : u q =ᶠ[𝓝 x] 0 := (hk.isClosed.isOpen_compl.eventually_mem hx).mono
      (fun y hy => hs q y hy)
    exact ((vanished he n) j hj).trans hd.le
end Jets

section Projective

/-- A bump supported in the half-width neighborhood of 1. -/
def denominatorBump : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

def safeDen (t : ℝ) : ℝ := 1 + denominatorBump t * (t - 1)

theorem safeDen_pos (t : ℝ) : 0 < safeDen t := by
  unfold safeDen
  by_cases h : 1/2 ≤ dist t 1
  · rw [denominatorBump.zero_of_le_dist h]
    simp
  · have hh : -(1/2 : ℝ) < t - 1 := by
      rw [Real.dist_eq] at h
      exact (abs_lt.mp (lt_of_not_ge h)).1
    have hn : 0 ≤ denominatorBump t := denominatorBump.nonneg
    have ho : denominatorBump t ≤ 1 := denominatorBump.le_one
    nlinarith

theorem safeDen_eq {t : ℝ} (h : dist t 1 ≤ 1/4) : safeDen t = t := by
  unfold safeDen
  rw [denominatorBump.one_of_mem_closedBall (mem_closedBall.mpr h), one_mul, add_sub_cancel]

theorem safeDen_smooth : ContDiff ℝ ∞ safeDen :=
  contDiff_const.add (denominatorBump.contDiff.mul (contDiff_id.sub contDiff_const))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev ProjectiveParam (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E × ℝ) →L[ℝ] (E × ℝ)

/-- Affine chart expression for a projective matrix, on the domain of the chart. -/
def projective (M : ProjectiveParam E) (x : E) : E := ((M (x,1)).2)⁻¹ • (M (x,1)).1

def spaceBump (E : Type) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨3, 4, by norm_num, by norm_num⟩

variable [FiniteDimensional ℝ E]

def projectiveDrift (M : ProjectiveParam E) (x : E) : E :=
  spaceBump E x • ((safeDen (M (x,1)).2)⁻¹ • (M (x,1)).1 - x)

theorem projectiveDrift_smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ContDiff ℝ ∞ (fun z : ProjectiveParam E × E => projectiveDrift z.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : ProjectiveParam E × E => z.1 (z.2, 1)) :=
    contDiff_fst.clm_apply (contDiff_snd.prodMk contDiff_const)
  exact ((spaceBump E).contDiff.comp contDiff_snd).smul
    ((((safeDen_smooth.comp h.snd).inv fun z => (safeDen_pos _).ne').smul h.fst).sub contDiff_snd)

theorem projectiveDrift_id :
    projectiveDrift (1 : ProjectiveParam E) = 0 := by
  funext x
  simp [projectiveDrift, safeDen]

theorem projectiveDrift_zero (M : ProjectiveParam E) {x : E} (hx : 4 ≤ ‖x‖) :
    projectiveDrift M x = 0 := by
  unfold projectiveDrift
  have h : 4 ≤ dist x (0 : E) := by simpa using hx
  rw [(spaceBump E).zero_of_le_dist h, zero_smul]

theorem projectiveDrift_small (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ M : ProjectiveParam E in 𝓝 1, Size (projectiveDrift M) n δ := by
  let := FiniteDimensional.proper ℝ E
  apply eventually_size_of_jointly_smooth projectiveDrift (projectiveDrift_smooth E)
    (isCompact_closedBall (0 : E) 4) _ projectiveDrift_id n hd
  intro M x hx
  exact projectiveDrift_zero M (le_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h)))

theorem projective_agreement {M : ProjectiveParam E} (hm : ‖M - 1‖ ≤ 1/16)
    {x : E} (hx : ‖x‖ ≤ 3) : x + projectiveDrift M x = projective M x := by
  have hxt : ‖(x, (1:ℝ))‖ ≤ 3 := by rw [Prod.norm_def]; exact max_le hx (by norm_num)
  have hM : ‖(M - 1) (x, 1)‖ ≤ 1/4 :=
    ((M - 1).le_of_opNorm_le hm _).trans ((mul_le_mul_of_nonneg_left hxt
      (by norm_num : (0:ℝ) ≤ 1/16)).trans (by norm_num))
  have hd : dist (M (x,1)).2 1 ≤ 1/4 := by
    rw [dist_eq_norm]
    rw [Prod.norm_def] at hM
    exact le_of_max_le_right hM
  unfold projectiveDrift projective
  rw [(spaceBump E).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx),
    safeDen_eq hd, one_smul, add_sub_cancel]

end Projective

section Inverse

/-- Uniform inverse control through exactly the requested finite order.
The inductive estimate on the top derivative requires only the lower inverse jets. -/
theorem inverse_threshold (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → E},
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → v = -(u ∘ (v+id)) →
      (∀ z, ‖fderiv ℝ u z‖ ≤ 1/2) → Size u n δ → Size v n b := by
  let c := 2 * Calculus.cost n
  have hc : 0 < c := mul_pos (by norm_num) (zero_lt_one.trans_le (Calculus.cost_ge n))
  let δ := min 1 b / c
  have he : c * δ = min 1 b := mul_div_cancel₀ _ hc.ne'
  refine ⟨δ, div_pos (lt_min zero_lt_one hb) hc, ?_⟩
  intro E _ _ u v hu hv heq _ h
  have hleft : Function.LeftInverse (u + id) (v + id) := by
    intro x
    change u (v x + x) + (v x + x) = x
    have hx : v x = -u (v x + x) := congrFun heq x
    have hz : u (v x + x) + v x = 0 := add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp hx.symm)
    rw [← add_assoc, hz, zero_add]
  have hs : Size (u + id - id) n δ := by rwa [add_sub_cancel_right]
  have hc1 : 2 * Calculus.cost n * δ ≤ 1 := he.trans_le (min_le_left _ _)
  have hu' : ContDiff ℝ n (u + id) := (hu.add contDiff_id).of_le (by simp)
  have hv' : ContDiff ℝ n (v + id) := (hv.add contDiff_id).of_le (by simp)
  have hi := Calculus.inverse hu' hv' hleft hs hc1
  rw [add_sub_cancel_right] at hi
  have hcb : 2 * Calculus.cost n * δ ≤ b := he.trans_le (min_le_right _ _)
  exact fun x j hj => (hi x j hj).trans hcb

private theorem realize_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : E → E} (h : ContDiff ℝ ∞ u)
    (hd : ∀ z, ‖fderiv ℝ u z‖ ≤ 1/2) :
    ∃ e : Equiv.Perm E, ContDiff ℝ ∞ (⇑e) ∧ ContDiff ℝ ∞ (⇑e.symm) ∧
      ∀ z, e z = z + u z := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, contDiff_id, contDiff_id, fun _ => hE.elim _ _⟩
  let K : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hK : K < 1 := NNReal.coe_lt_coe.mp (by change (1:ℝ)/2 < 1; norm_num)
  obtain ⟨g, hg, hs, hi⟩ := FiniteOrderTools.Factor.perturbation h hK
    (fun z => NNReal.coe_le_coe.mp (hd z))
  exact ⟨g.toEquiv, hs, hi, hg⟩
end Inverse

section Extension
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both displacement norms through order r+1 are at most b/4, giving strict
smallness of their sum at positive b. -/
structure Good (r : ℕ) (b : ℝ) (g : E ≃ₜ E) : Prop where
  smooth : ContDiff ℝ ∞ g
  inverse : ContDiff ℝ ∞ g.symm
  outside : ∀ x, 4 ≤ ‖x‖ → g x = x
  forward_size : Size ((g : E → E) - id) (r+1) (b/4)
  inverse_size : Size ((g.symm : E → E) - id) (r+1) (b/4)

theorem Good.outside_inv {r : ℕ} {b : ℝ} {g : E ≃ₜ E} (h : Good r b g)
    (x : E) (hx : 4 ≤ ‖x‖) : g.symm x = x := by
  exact (congrArg g.symm (h.outside x hx)).symm.trans (g.symm_apply_apply _)

theorem Good.moves {r : ℕ} {b : ℝ} {g : E ≃ₜ E} (h : Good r b g) (x : E) :
    ‖g x - x‖ ≤ b/4 :=
  (h.forward_size x).value

theorem Good.inverse_moves {r : ℕ} {b : ℝ} {g : E ≃ₜ E} (h : Good r b g) (x : E) :
    ‖g.symm x - x‖ ≤ b/4 :=
  (h.inverse_size x).value

theorem Good.forward_one {r : ℕ} {b : ℝ} {g : E ≃ₜ E} (h : Good r b g) :
    ContDiff ℝ 1 g := h.smooth.of_le (by simp)

theorem Good.inverse_one {r : ℕ} {b : ℝ} {g : E ≃ₜ E} (h : Good r b g) :
    ContDiff ℝ 1 g.symm := h.inverse.of_le (by simp)

variable [FiniteDimensional ℝ E]

/-- Construct both sides of the cutoff diffeomorphism before invoking any
spectral theorem. A is the matrix of the inverse projective change. -/
theorem projective_cutoff (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ A : ProjectiveParam E in 𝓝 1, ∃ g : E ≃ₜ E, Good r b g ∧
      ∀ y, ‖y‖ ≤ 3 → g.symm y = projective A y := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨δ, hd, hbound⟩ := inverse_threshold (r+1) (by positivity : 0 < b/4)
  have hsmall : 0 < min δ (min (b/4) (1/2)) := by positivity
  have hnear : ∀ᶠ A : ProjectiveParam E in 𝓝 1, ‖A - 1‖ ≤ 1/16 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ProjectiveParam E)
      (by norm_num : (0:ℝ) < 1/16)] with A hA
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hA).le
  filter_upwards [projectiveDrift_small (E := E) (r+1) hsmall, hnear] with A hs hm
  let u := projectiveDrift A
  have hu : ContDiff ℝ ∞ u := (projectiveDrift_smooth E).comp (contDiff_const.prodMk contDiff_id)
  have h₁ (z : E) : ‖fderiv ℝ u z‖ ≤ 1/2 := by
    rw [← norm_iteratedFDeriv_one]
    exact (hs z 1 (by omega)).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e, he, hei, heq⟩ := realize_small hu h₁
  let g : E ≃ₜ E := ⟨e.symm, hei.continuous, he.continuous⟩
  let v : E → E := (g : E → E) - id
  have hv : ContDiff ℝ ∞ v := hei.sub contDiff_id
  have eq : v = -(u ∘ (v+id)) := by
    funext x
    have hx : e.symm x + u (e.symm x) = x :=
      (heq _).symm.trans (e.apply_symm_apply x)
    simp only [v, Pi.sub_apply, id_eq, Pi.neg_apply, Function.comp_apply, sub_add_cancel]
    change e.symm x - x = -u (e.symm x)
    rw [sub_eq_iff_eq_add, neg_add_eq_sub]
    exact eq_sub_of_add_eq hx
  have hvsize := hbound hu hv eq h₁ (fun x => (hs x).mono le_rfl (min_le_left _ _))
  have heq' : (g.symm : E → E) - id = u := by
    funext x
    change e x - x = _
    rw [heq, add_sub_cancel_left]
  refine ⟨g, ⟨hei, he, ?_, hvsize, ?_⟩, ?_⟩
  · intro x hx
    have H : e x = x := (heq x).trans (by rw [show u x = 0 from projectiveDrift_zero A hx, add_zero])
    exact (congrArg e.symm H).symm.trans (e.symm_apply_apply _)
  · rw [heq']
    exact fun x => (hs x).mono le_rfl ((min_le_right _ _).trans (min_le_left _ _))
  · exact fun y hy => (heq y).trans (projective_agreement hm hy)
end Extension
end Critical.Spectral

