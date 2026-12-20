import FiniteDirect.TransportStatement
import FiniteDirect.FrameAmbient
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Separating finitely many moving centers

Drop the redundant barycentric coordinate and approximate on the resulting
compact set by a smooth ambient map. A single small vector, multiplied by
distinct scalars, then separates all centers for every parameter.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Filter Set MeasureTheory
open FiniteOrderTools.FiniteGerms.Front (ambient_average)
open scoped Topology ContDiff

variable {n h m : ℕ}

private def project (t : Δ h) (i : Fin h) : ℝ := t.val i.succ

private lemma project_continuous : Continuous (project (h := h)) :=
  continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val

private lemma project_injective : Function.Injective (project (h := h)) := by
  intro t u e
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => congrFun e j) i
  have hs := t.property.2.trans u.property.2.symm
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
  change t.val 0 + ∑ j, project t j = u.val 0 + ∑ j, project u j at hs
  rw [e] at hs
  exact add_right_cancel hs

private lemma approximate_center (f : Δ h → E n) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : (Fin h → ℝ) → E n, Differentiable ℝ P ∧ ∀ t, dist (P (project t)) (f t) < ε := by
  let U (t : Δ h) := {s : Δ h | ‖f t - f s‖ < ε/2}
  have ho (t : Δ h) : IsOpen (U t) :=
    isOpen_lt (continuous_const.sub hf).norm continuous_const
  have hl (t : Δ h) : t ∈ U t := by
    change ‖f t - f t‖ < ε / 2
    rw [sub_self,norm_zero]
    exact half_pos he
  obtain ⟨s,w,hw,hn,ht,hz⟩ :=
    ambient_average project project_continuous project_injective U ho hl
  let P (x : Fin h → ℝ) := ∑ t ∈ s, w t x • f t
  have hP : ContDiff ℝ ∞ P :=
    ContDiff.sum fun t _ => (hw t).smul (g := fun _ => f t) contDiff_const
  refine ⟨P,hP.differentiable (by simp),?_⟩
  intro t
  have hav : P (project t) - f t = ∑ u ∈ s, w u (project t) • (f u - f t) := by
    have hsum : (∑ u ∈ s, w u (project t) • f t) = f t := by
      rw [← Finset.sum_smul,ht,one_smul]
    simp only [smul_sub,Finset.sum_sub_distrib,hsum]
    rfl
  rw [dist_eq_norm,hav]
  apply lt_of_le_of_lt _ (half_lt_self he)
  calc
    _ ≤ ∑ u ∈ s, ‖w u (project t) • (f u - f t)‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ s, w u (project t) * (ε/2) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [norm_smul,Real.norm_of_nonneg (hn _ _)]
      by_cases hu : t ∈ U u
      · exact mul_le_mul_of_nonneg_left (le_of_lt hu) (hn _ _)
      rw [hz u t hu,zero_mul,zero_mul]
    _ = ε/2 := by rw [← Finset.sum_mul,ht,one_mul]

private lemma avoid {ι : Type} [Countable ι] (hh : h < n)
    (F : ι → (Fin h → ℝ) → E n) (hd : ∀ i, Differentiable ℝ (F i)) :
    Dense (⋃ i, range (F i))ᶜ := by
  have hdim : dimH (⋃ i, range (F i)) ≤ Module.finrank ℝ (Fin h → ℝ) := by
    rw [dimH_iUnion]
    exact iSup_le fun i => (hd i).dimH_range_le
  have hlt : Module.finrank ℝ (Fin h → ℝ) < Module.finrank ℝ (E n) := by
    simpa only [E,Module.finrank_pi,finrank_euclideanSpace,Fintype.card_fin] using hh
  exact dense_compl_of_dimH_lt_finrank (hdim.trans_lt (Nat.cast_lt.mpr hlt))

private lemma small_shift (hh : h < n) (P : Fin m → (Fin h → ℝ) → E n)
    (hp : ∀ i, Differentiable ℝ (P i)) {ε : ℝ} (he : 0 < ε) :
    ∃ w : Fin m → E n, (∀ i, ‖w i‖ < ε) ∧
      ∀ t, Function.Injective (fun i => P i t + w i) := by
  let α (i : Fin m) : ℝ := i.val
  have ha : Function.Injective α := fun _ _ h => Fin.ext (Nat.cast_injective h)
  let F (ij : Fin m × Fin m) (x : Fin h → ℝ) :=
    (α ij.1 - α ij.2)⁻¹ • (P ij.2 x - P ij.1 x)
  have hd (ij : Fin m × Fin m) : Differentiable ℝ (F ij) :=
    ((hp ij.2).sub (hp ij.1)).const_smul (α ij.1 - α ij.2)⁻¹
  have hs : ∀ᶠ v : E n in 𝓝 0, ∀ i, ‖α i • v‖ < ε := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun v : E n => α i • v) := continuous_const_smul (α i)
    exact hc.norm.continuousAt.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨v,hv,hout⟩ := mem_closure_iff_nhds.mp (avoid hh F hd 0) _ hs
  refine ⟨fun i => α i • v,hv,?_⟩
  intro t i j hij
  by_contra hn
  have e : (α i - α j) • v = P j t - P i t := by
    rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (α i • v)]
    exact hij
  apply hout
  refine mem_iUnion.mpr ⟨(i,j),t,?_⟩
  change (α i - α j)⁻¹ • (P j t - P i t) = v
  rw [← e,inv_smul_smul₀ (sub_ne_zero.mpr (ha.ne hn))]

/-- Uniformly approximate a finite family of centers by one without
collisions, when the spatial dimension exceeds the parameter dimension. -/
theorem separate_centers {n h m : ℕ} (hh : h < n) (c : Δ h → Fin m → E n)
    (hc : ∀ i, Continuous (fun t => c t i)) (ε : ℝ) (he : 0 < ε) :
    ∃ b : Δ h → Fin m → E n, (∀ i, Continuous (fun t => b t i)) ∧
      (∀ t, Function.Injective (b t)) ∧ ∀ t i, dist (b t i) (c t i) < ε := by
  choose P hp hclose using fun i => approximate_center (fun t => c t i) (hc i) (half_pos he)
  obtain ⟨w,hw,hi⟩ := small_shift hh P hp (half_pos he)
  refine ⟨fun t i => P i (project t) + w i,?_,fun t => hi (project t),?_⟩
  · exact fun i => ((hp i).continuous.comp project_continuous).add continuous_const
  intro t i
  refine lt_of_le_of_lt (dist_triangle _ (P i (project t)) _) ?_
  rw [dist_eq_norm,add_sub_cancel_left]
  exact (add_lt_add (hw i) (hclose i t)).trans_eq (add_halves ε)

end HTRange.Geo
