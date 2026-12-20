import Gap.WCore
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Realizing the coordinatewise inverse maps by compactly supported motions

The parameters for different coordinates are independent. A single radial
cutoff in the ambient Euclidean space gives the support bound. -/
noncomputable section
namespace Gap.W
open Critical.Spectral FiniteOrderTools.Rapid Metric Filter
open scoped Topology ContDiff NNReal

variable {n : ℕ}

private abbrev Param (n : ℕ) := Fin n → ℝ × ℝ × ℝ × ℝ

private def coords (A : Fin n → Mat ℝ) : Param n :=
  fun i => ((A i).a, (A i).b, (A i).c, (A i).d)

private def mats (p : Param n) : Fin n → Mat ℝ :=
  fun i => ⟨(p i).1, (p i).2.1, (p i).2.2.1, (p i).2.2.2⟩

private def origin (n : ℕ) : Param n := fun _ => (1, 0, 0, 1)

private lemma near_coords {δ : ℝ} (hδ : 0 ≤ δ) {A : Fin n → Mat ℝ}
    (h : ∀ i, (A i).Near δ) : dist (coords A) (origin n) ≤ δ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hδ).mpr
  intro i
  simpa only [Pi.sub_apply, coords, origin, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, sub_zero, max_le_iff, Mat.Near] using h i

private def drift (p : Param n) (x : E n) : E n :=
  spaceBump (E n) x • (xy (mats p) x - x)

private lemma drift_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun z : Param n × E n => drift z.1 z.2) := by
  have hx : ContDiff ℝ ∞ (fun z : Param n × E n => xy (mats z.1) z.2) := by
    apply (contDiff_piLp 2).mpr
    intro i
    have hp : ContDiff ℝ ∞ (fun z : Param n × E n => z.1 i) :=
      (ContinuousLinearMap.proj i : Param n →L[ℝ] ℝ × ℝ × ℝ × ℝ).contDiff.comp contDiff_fst
    have hy : ContDiff ℝ ∞ (fun z : Param n × E n => z.2 i) :=
      (contDiff_piLp_apply 2 (i := i)).comp contDiff_snd
    exact ((hp.fst.mul hy).add hp.snd.fst).div
      (safeDen_smooth.comp ((hp.snd.snd.fst.mul hy).add hp.snd.snd.snd))
      (fun _ => (safeDen_pos _).ne')
  exact ((spaceBump (E n)).contDiff.comp contDiff_snd).smul (hx.sub contDiff_snd)

private lemma drift_origin (n : ℕ) : drift (origin n) = 0 := by
  funext x
  have he : xy (mats (origin n)) x = x := by
    ext i
    change raw (mats (origin n) i) (x i) = x i
    simp [raw, mats, origin, Mat.den, safeDen]
  rw [drift, he, sub_self, smul_zero]
  rfl

private lemma drift_zero (p : Param n) {x : E n} (hx : 4 ≤ ‖x‖) : drift p x = 0 := by
  have h : 4 ≤ dist x (0 : E n) := by simpa using hx
  rw [drift, (spaceBump (E n)).zero_of_le_dist h, zero_smul]

private lemma realize {u : E n → E n} (h : ContDiff ℝ ∞ u)
    (hd : ∀ z, ‖fderiv ℝ u z‖ ≤ 1/2) :
    ∃ e : Equiv.Perm (E n), ContDiff ℝ ∞ (⇑e) ∧ ContDiff ℝ ∞ (⇑e.symm) ∧
      ∀ z, e z = z + u z := by
  rcases subsingleton_or_nontrivial (E n) with hE | hE
  · exact ⟨1, contDiff_id, contDiff_id, fun _ => hE.elim _ _⟩
  let K : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hK : K < 1 := NNReal.coe_lt_coe.mp (by change (1:ℝ)/2 < 1; norm_num)
  obtain ⟨g, hg, hs, hi⟩ := FiniteOrderTools.Factor.perturbation h hK
    (fun z => NNReal.coe_le_coe.mp (hd z))
  exact ⟨g.toEquiv, hs, hi, hg⟩

/-- A common entrywise tolerance gives the required joint finite-order
bounds. The local formula is imposed on the inverse for half-density pullback. -/
theorem cutoff (n r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Fin n → Mat ℝ, (∀ i, (A i).Near δ) →
      ∃ g : E n ≃ₜ E n, Good r b g ∧ ∀ y : E n, ‖y‖ ≤ 3 → g.symm y = xy A y := by
  obtain ⟨σ, hσ, hbound⟩ := inverse_threshold (r+1) (by positivity : 0 < b/4)
  have hsmall : 0 < min σ (min (b/4) (1/2)) := by positivity
  have ht : ∀ᶠ p in 𝓝 (origin n), Size (drift p) (r+1) (min σ (min (b/4) (1/2))) := by
    apply eventually_size_of_jointly_smooth drift (drift_smooth n)
      (isCompact_closedBall (0 : E n) 4) _ (drift_origin n) (r+1) hsmall
    intro p x hx
    exact drift_zero p (le_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h))
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro A hA
  have hs := hnear (y := coords A)
    ((near_coords (half_pos hδ).le hA).trans_lt (half_lt_self hδ))
  let u := drift (coords A)
  have hu : ContDiff ℝ ∞ u := (drift_smooth n).comp (contDiff_const.prodMk contDiff_id)
  have h₁ (z : E n) : ‖fderiv ℝ u z‖ ≤ 1/2 := by
    rw [← norm_iteratedFDeriv_one]
    exact (hs z 1 (by omega)).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e, he, hei, heq⟩ := realize hu h₁
  let g : E n ≃ₜ E n := ⟨e.symm, hei.continuous, he.continuous⟩
  let v : E n → E n := (g : E n → E n) - id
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
  have heq' : (g.symm : E n → E n) - id = u := by
    funext x
    change e x - x = _
    rw [heq, add_sub_cancel_left]
  refine ⟨g, ⟨hei, he, ?_, hvsize, ?_⟩, ?_⟩
  · intro x hx
    have H : e x = x := (heq x).trans (by rw [show u x = 0 from drift_zero _ hx, add_zero])
    exact (congrArg e.symm H).symm.trans (e.symm_apply_apply _)
  · rw [heq']
    exact fun x => (hs x).mono le_rfl ((min_le_right _ _).trans (min_le_left _ _))
  · intro y hy
    refine (heq y).trans ?_
    unfold u drift
    rw [(spaceBump (E n)).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy),
      one_smul, add_sub_cancel]
    rfl

end Gap.W
