import TransportPlots
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A nonconstant test in every positive simplex dimension

A small compactly supported perturbation moves the origin at the
barycenter. Its displacement is multiplied by the product of all
barycentric coordinates so that every face is stationary.
-/

noncomputable section
namespace SmoothTransport.Test
open HaefligerThurston
open scoped Topology ContDiff
open Set Metric

variable {n k : ℕ}

lemma coord_omit (t : Δ k) (i : Fin (k+2)) :
    (stdSimplex.map i.succAbove t).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
  simp [FunOnFinite.linearMap_apply_apply]

lemma pulse_prod (d : ℕ) :
    ContDiff ℝ ∞ (fun u : Parameters d => ∏ i, u i) :=
  contDiff_prod (f:=fun i (p : Parameters d) => p i)
    (fun i _ => (ContinuousLinearMap.proj i : Parameters d →L[ℝ] ℝ).contDiff)

lemma pulse_le (z : AffinePlot.Point (k+1)) : (∏ i, z.val i) ≤ 1 :=
  Finset.prod_le_one (fun i _ => z.property.1 i)
    (fun i _ => stdSimplex.le_one (show Δ (k+1) from z) i)

lemma pulse_last (k : ℕ) : ∏ i, (AffinePlot.last (k+1)).val i = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ 0)
  change (Pi.single (Fin.last (k+1)) 1 : Fin (k+2) → ℝ) 0 = 0
  exact Pi.single_eq_of_ne (by intro he; have := congrArg Fin.val he; simp at this) _

lemma pulse_center (k : ℕ) :
    ∏ i, (stdSimplex.barycenter : Δ (k+1)).val i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [stdSimplex.barycenter_apply,Fintype.card_fin]
  positivity

lemma bump (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] :
    ∃ v : V → V, ContDiff ℝ ∞ v ∧ v 0 ≠ 0 ∧
      (∀ x, 2 < ‖x‖ → v x = 0) ∧ ∀ x, ‖fderiv ℝ v x‖ ≤ 1/4 := by
  obtain ⟨w,hw⟩ := exists_ne (0:V)
  let φ : ContDiffBump (0:V) := ⟨1,2,by norm_num,by norm_num⟩
  let u := fun x : V => φ x • w
  have hu : ContDiff ℝ ∞ u := φ.contDiff.smul contDiff_const
  have hc : HasCompactSupport u :=
    HasCompactSupport.smul_right (f' := fun _ => w) φ.hasCompactSupport
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hu.continuous_fderiv (by simp))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let δ : ℝ := 1/(4*(M+1))
  have hp : 0 < δ := by unfold δ;positivity
  have hm : δ*M ≤ 1/4 := by
    have e : δ * (4*(M+1)) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨δ • u,contDiff_const.smul hu,?_,?_,?_⟩
  · have he := φ.one_of_mem_closedBall (show (0:V) ∈ closedBall (0:V) 1 by simp)
    have hv : u 0 ≠ 0 := by simpa [u,he] using hw
    exact smul_ne_zero hp.ne' hv
  · intro x hx
    have e := φ.zero_of_le_dist (show (2:ℝ) ≤ dist x 0 by rw [dist_zero_right];exact hx.le)
    simp [u,e]
  intro x
  rw [fderiv_const_smul (hu.differentiable (by simp) x),norm_smul,Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left (hM x) hp.le).trans hm

lemma family (k : ℕ) {u : E n → E n} (hu : ContDiff ℝ ∞ u)
    (hs : ∀ x, 2 < ‖x‖ → u x = 0) (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ 1/4) :
    ∃ F : AffinePlot.Point (k+1) → Rapid.Diff (E n), AffinePlot.Admits F ∧
      ∀ t x, F t • x = x + (∏ i, t.val i) • u x := by
  let d := fun p : AffinePlot.Param (k+1) => (∏ i, p i) • u
  have hd : AffinePlot.Varies (fun t : AffinePlot.Point (k+1) => d t.val) := by
    refine ⟨d,2,univ,isOpen_univ,subset_univ _,fun _ => rfl,?_,?_⟩
    · intro p _ x hx
      simp [d,hs x hx]
    intro z _
    have hz : ContDiff ℝ ∞ (Function.uncurry d) :=
      ((pulse_prod (k+1)).comp contDiff_fst).smul (hu.comp contDiff_snd)
    exact hz.contDiffAt
  apply hd.realize
  intro t x
  have ht : 0 ≤ ∏ i, t.val i := Finset.prod_nonneg (fun i _ => t.property.1 _)
  unfold d
  rw [fderiv_const_smul (hu.differentiable (by simp) x),norm_smul,Real.norm_of_nonneg ht]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pulse_le t)).trans (hb x)

theorem motion (n k : ℕ) [NeZero n] :
    ∃ v : AffinePlot.Plot (E n) (k+1),
      v.val (stdSimplex.barycenter : Δ (k+1)) • (0:E n) ≠ 0 ∧
        ∀ i : Fin (k+2), ∀ t : Δ k, v.val (stdSimplex.map i.succAbove t) = 1 := by
  obtain ⟨u,hu,hn,hs,hb⟩ := bump (E n)
  obtain ⟨F,hF,eF⟩ := family k hu hs hb
  have stop (z : AffinePlot.Point (k+1)) (h : ∏ i, z.val i = 0) : F z = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E n)
    intro x
    rw [eF,h,zero_smul,add_zero,one_smul]
  refine ⟨⟨F,hF,stop _ (pulse_last _)⟩,?_,?_⟩
  · change F (stdSimplex.barycenter : Δ (k+1)) • (0:E n) ≠ 0
    erw [eF,zero_add]
    exact smul_ne_zero (pulse_center k) hn
  exact fun i t => stop _ (Finset.prod_eq_zero (Finset.mem_univ i) (coord_omit t i))

end SmoothTransport.Test
