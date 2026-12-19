import PlaceProfile

/-!
# Joint estimates on the motion and its inverse

Include time as an extra passive coordinate of a genuine compactly
supported diffeomorphism. A separate scalar parameter measures the
size of the pulse. Uniform joint estimates follow by differentiating
in space and time on the fixed compact support.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts AffinePlot Set Metric Real
open scoped ContDiff

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K c : ℝ}

def timedMap (p : ℝ → Diff X) (h : ContDiff ℝ ∞ (applyFamily p))
    {R : ℝ} (hr : Inside (totalMap p) R) : Diff (ℝ × X) := by
  have hb : ContDiff ℝ ∞ (applyFamily (fun t => (p t)⁻¹)) := by
    rw [contDiff_iff_contDiffAt]
    exact fun q => inverse_smooth (q:=q) (F:=p) h.contDiffAt
  exact ⟨totalMap p,contDiff_fst.prodMk h,contDiff_fst.prodMk hb,R,hr⟩

set_option maxHeartbeats 650000 in
lemma at_strength (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) (u : ℝ) :
    ContDiff ℝ ∞ (applyFamily (fun t => profile E K hc m (u,t))) := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ × E => ((u,z.1),z.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  change ContDiff ℝ ∞ (applyFamily (profile E K hc m) ∘ (fun z : ℝ × ℝ × E => ((u,z.1),z.2)))
  exact (profile_smooth (E:=E) K hc m).comp hg

lemma at_support (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) (u : ℝ) :
    Inside (totalMap (fun t => profile E K hc m (u,t))) (|K|+5) := by
  intro z hz
  rw [Prod.norm_def,Real.norm_eq_abs] at hz
  rcases lt_max_iff.mp hz with he|he
  · have h₀ : intensity c (u,z.1) = 0 := by
      rw [intensity,clock_out (show 2 ≤ |z.1| by linarith [abs_nonneg K]),mul_zero,zero_mul]
    exact Prod.ext rfl (show profile E K hc m (u,z.1) • z.2 = z.2 by
      rw [profile_off K hc m h₀,one_smul])
  · exact Prod.ext rfl (profile_support K hc m (u,z.1) _ he)

def tube (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) (u : ℝ) :=
  timedMap (fun t => profile E K hc m (u,t)) (at_strength K hc m u) (at_support K hc m u)

lemma tube_apply (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) (u t : ℝ) (x : ℝ × E) :
    tube E K hc m u • (t,x) = (t,profile E K hc m (u,t) • x) := rfl

lemma tube_inverse (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) (u t : ℝ) (x : ℝ × E) :
    (tube E K hc m u)⁻¹ • (t,x) = (t,(profile E K hc m (u,t))⁻¹ • x) := rfl

lemma tube_zero (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) : tube E K hc m 0 = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=ℝ × ℝ × E)
  rintro ⟨t,x⟩
  rw [tube_apply,profile_off K hc m (by simp [intensity,strength]),one_smul,one_smul]

set_option maxHeartbeats 650000 in
lemma tube_regular (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) :
    Regular (Icc (-1:ℝ) 1) (tube E K hc m) := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × E => ((z.1,z.2.1),z.2.2)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have hf : ContDiff ℝ ∞ (applyFamily (tube E K hc m)) := by
    change ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × E =>
      (z.2.1, applyFamily (profile E K hc m) ((z.1,z.2.1),z.2.2)))
    exact (contDiff_fst.comp contDiff_snd).prodMk ((profile_smooth (E:=E) K hc m).comp hg)
  exact ⟨|K|+5,univ,isOpen_univ,subset_univ _,fun u _ => at_support K hc m u,
    fun _ _ => hf.contDiffAt⟩

lemma tube_rate (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (-1:ℝ) 1, ∀ x : ℝ × ℝ × E,
      ‖iteratedFDeriv ℝ n (move (tube E K hc m u)) x‖ ≤ C * |u| := by
  obtain ⟨C,hC,he⟩ := Stairs.ratio_rate isCompact_Icc (convex_Icc _ _)
    (tube_regular (E:=E) K hc m) (r:=|K|+5) (fun u _ => at_support K hc m u) n
  refine ⟨C,hC,?_⟩
  intro u hu x
  have h := he u hu 0 (by norm_num) x
  rwa [tube_zero,inv_one,mul_one,dist_zero_right,Real.norm_eq_abs] at h

end HaefligerThurston.Placement
