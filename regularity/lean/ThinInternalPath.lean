import ThinInternalChart
import NearbyPath
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Localizing an arbitrary smooth path of spatial permutations

Each sufficiently short increment, cut off on a specified compact
track, is a compactly supported small displacement. The predicate
that a compact isotopy represents the path on the given ball is
locally constant in time.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Set Metric Topology Real Shifts AffinePlot
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R : ℝ} {p : ℝ → Spatial E}

omit [FiniteDimensional ℝ E] in
lemma isotopic_inv {g : Diff E} (h : Isotopic g) : Isotopic g⁻¹ := by
  obtain ⟨q,r,hq⟩ := h
  refine ⟨fun t => (q t)⁻¹,r,?_,?_,fun t => (hq.inside t).inv,hq.inverse,?_⟩
  · intro t ht
    rw [hq.start t ht,inv_one]
  · intro t ht
    rw [hq.finish t ht]
  · simpa only [inv_inv] using hq.forward

omit [FiniteDimensional ℝ E] in
lemma isotopic_mul {g h : Diff E} (hg : Isotopic g) (hh : Isotopic h) :
    Isotopic (g*h) := by
  obtain ⟨_,_,u⟩ := hg
  obtain ⟨_,_,v⟩ := hh
  exact ⟨_,_,u.mul v⟩

lemma small_endpoint {u : E → E} (hu : ContDiff ℝ ∞ u)
    (hs : ∀ z, R < ‖z‖ → u z = 0) (hd : ∀ z, ‖fderiv ℝ u z‖ ≤ 1/2) :
    ∃ g : Diff E, Isotopic g ∧ ∀ z, g • z = z + u z := by
  have he (t : ℝ) (z : E) : ‖fderiv ℝ (smoothTransition t • u) z‖ ≤ 1/2 := by
    rw [fderiv_const_smul (hu.differentiable (by simp) _),norm_smul,
      Real.norm_of_nonneg (smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one t)).trans (hd z)
  have ho (t : ℝ) (z : E) (hz : R < ‖z‖) : smoothTransition t • u z = 0 := by
    rw [hs z hz,smul_zero]
  choose q hq hv using fun t => AffinePlot.single_shift (contDiff_const.smul hu) (ho t) (he t)
  have hf : ContDiff ℝ ∞ (applyFamily q) := by
    have e : applyFamily q = fun z : ℝ × E => z.2 + smoothTransition z.1 • u z.2 :=
      funext fun z => hv _ _
    rw [e]
    exact contDiff_snd.add ((smoothTransition.contDiff.comp contDiff_fst).smul (hu.comp contDiff_snd))
  refine ⟨q 1,⟨q,R,?_,?_,hq,hf,?_⟩,?_⟩
  · intro t ht
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
    intro z
    simp [hv,smoothTransition.zero_of_nonpos ht]
  · intro t ht
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
    intro z
    simp only [hv,smoothTransition.one_of_one_le ht,smoothTransition.one]
  · rw [contDiff_iff_contDiffAt]
    exact fun y => inverse_smooth (q:=y) (F:=q) hf.contDiffAt
  · intro z
    simp [hv,smoothTransition.one]

lemma near_zero {f : ℝ → E → E} {t : ℝ}
    (h : ContDiff ℝ ∞ (fun q : ℝ × E => f q.1 q.2))
    (he : ∀ z, f t z = 0) (hs : ∀ s z, R < ‖z‖ → f s z = 0) :
    ∀ᶠ s in 𝓝 t, ∀ z, ‖fderiv ℝ (f s) z‖ ≤ 1/2 := by
  have q : ∀ᶠ s in 𝓝 t, ∀ z ∈ closedBall (0:E) R, ‖fderiv ℝ (f s) z‖ < 1/2 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    have e : ‖fderiv ℝ (f t) z‖ < 1/2 := by
      rw [show f t = fun _ => 0 from funext he,fderiv_const_apply,norm_zero]
      norm_num
    exact (Nearby.first_cont h).norm.continuousAt (x:=(t,z)) |>.eventually (gt_mem_nhds e)
  filter_upwards [q] with s hk
  intro z
  by_cases hz : z ∈ closedBall (0:E) R
  · exact (hk z hz).le
  have e : f s =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
    exact hs s y (lt_of_not_ge fun hn => hy (mem_closedBall_zero_iff.mpr hn))
  rw [e.fderiv_eq,fderiv_const_apply,norm_zero]
  norm_num

lemma short_step (h : ContDiff ℝ ∞ (fun q : ℝ × E => (p q.1).perm q.2)) (R t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∃ g : Diff E, Isotopic g ∧
      ∀ z ∈ closedBall (0:E) R, g • ((p t).perm z) = (p s).perm z := by
  obtain ⟨r,hr⟩ := ((isCompact_closedBall (0:E) R).image
    (p t).smooth.continuous).isBounded.subset_closedBall (0:E)
  let χ : ContDiffBump (0:E) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  let f (s : ℝ) (z : E) := χ z • ((p s).perm ((p t).perm.symm z) - z)
  have hf : ContDiff ℝ ∞ (fun q : ℝ × E => f q.1 q.2) :=
    (χ.contDiff.comp contDiff_snd).smul ((h.comp
      (contDiff_fst.prodMk ((p t).inverse.comp contDiff_snd))).sub contDiff_snd)
  have he (z) : f t z = 0 := by simp [f]
  have hs (s z) (hz : χ.rOut < ‖z‖) : f s z = 0 := by
    unfold f
    rw [χ.zero_of_le_dist (by simpa using hz.le),zero_smul]
  filter_upwards [near_zero hf he hs] with s hd
  have hu : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨g,hg,e⟩ := small_endpoint hu (hs s) hd
  refine ⟨g,hg,?_⟩
  intro z hz
  have hin : (p t).perm z ∈ closedBall (0:E) χ.rIn :=
    closedBall_subset_closedBall (show r ≤ |r|+1 by linarith [le_abs_self r]) (hr ⟨z,hz,rfl⟩)
  rw [e]
  unfold f
  rw [χ.one_of_mem_closedBall hin,one_smul,Equiv.symm_apply_apply,add_sub_cancel]

def Reachable (F : Spatial E) : Prop :=
  ∃ p : ℝ → Spatial E, ContDiff ℝ ∞ (fun q : ℝ × E => (p q.1).perm q.2) ∧
    (p 0).perm = 1 ∧ p 1 = F

theorem Reachable.compact {F : Spatial E} (h : Reachable F) (R : ℝ) :
    ∃ g : Diff E, Isotopic g ∧ ∀ z ∈ closedBall (0:E) R, g • z = F.perm z := by
  obtain ⟨p,hp,e,rfl⟩ := h
  let P (s : ℝ) := ∃ g : Diff E, Isotopic g ∧ ∀ z ∈ closedBall (0:E) R, g • z = (p s).perm z
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro t
    filter_upwards [short_step hp R t] with s hi
    obtain ⟨g,hg,he⟩ := hi
    apply propext
    constructor
    · rintro ⟨u,hu,h₁⟩
      refine ⟨g⁻¹*u,isotopic_mul (isotopic_inv hg) hu,?_⟩
      intro z hz
      rw [mul_smul,h₁ _ hz,← he z hz,inv_smul_smul]
    · rintro ⟨u,hu,h₁⟩
      refine ⟨g*u,isotopic_mul hg hu,?_⟩
      intro z hz
      rw [mul_smul,h₁ _ hz,he z hz]
  change P 1
  rw [hl.apply_eq_of_preconnectedSpace 1 0]
  exact ⟨1,⟨_,_,Isotopy.one 0⟩,fun z _ => by rw [one_smul,e];rfl⟩

end HaefligerThurston.ThinArray.Internal
