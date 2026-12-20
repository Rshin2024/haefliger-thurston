import FactorJacobian

/-!
# Motion of the transported partition and the top coefficients

The affine maps move points by O(δ) only on bounded regions. Here the
estimate is needed when the *transported* cutoff is nonzero. The proof
uses its support at that point to keep the bound uniform on all space.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open Set Metric
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

lemma Atlas.cutoff_lip [FiniteDimensional ℝ X] (a : Atlas X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i x y, a.ρ i x ≤ a.ρ i y + L * ‖x-y‖ := by
  obtain ⟨M,hM,hd⟩ := a.ψ_uniform
  refine ⟨2*M,by positivity,?_⟩
  intro i x y
  have h (j : ℕ) (hj : j ≤ a.m) :
      |a.ψ j x - a.ψ j y| ≤ M * ‖x-y‖ := by
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (a.ψ_contDiff j).differentiable (by simp) z) (fun z _ => hd j hj z)
      (mem_univ y) (mem_univ x)
  have h0 := (abs_le.mp (h i.val i.isLt.le)).1
  have h1 := (abs_le.mp (h (i.val+1) i.isLt)).2
  rw [a.ψ_step,a.ψ_step] at h1
  linarith

namespace Data
variable {a : Atlas X} {δ η ε : ℝ} {g : X → X} (b : Data a δ η ε g)

lemma product_motion (j : ℕ) (hj : j ≤ a.m) (x : X) : ‖b.Φ j x-x‖ ≤ 2*j*η := by
  induction j with
  | zero => simp [Φ]
  | succ j ih =>
    let i : Fin a.m := ⟨j,hj⟩
    let z := b.T i x
    have ht : b.Φ (j+1) x = b.Φ j x + (1+δ) • (a.ρ i z • g z) := (b.transport i x).2
    have hr : a.ρ i z ≤ 1 :=
      (Finset.single_le_sum (f := fun l => a.ρ l z) (fun l _ => a.nonneg l z)
        (Finset.mem_univ i)).trans (a.total z)
    have hh : ‖(1+δ) • (a.ρ i z • g z)‖ ≤ 2*η := by
      have hd := b.δpos
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1+δ),
        Real.norm_of_nonneg (a.nonneg i z)]
      apply mul_le_mul (by linarith [b.δsmall]) _ (mul_nonneg (a.nonneg ..) (norm_nonneg _))
        (by norm_num)
      exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (b.small z)
    rw [ht,add_sub_right_comm]
    apply (norm_add_le ..).trans
    push_cast
    linarith [ih (by omega)]

lemma T_motion (i : Fin a.m) (x : X) (hm : a.ρ i (b.T i x) ≠ 0) :
    ‖b.T i x-x‖ ≤ (2*a.m+8)*δ := by
  let z := b.T i x
  let u := a.ψ i.val z • g z
  have hp : z ∈ patch (a.p i) := a.supp i (subset_tsupport _ hm)
  have hz : ‖z‖ ≤ 2 ∧ ‖a.p i‖ ≤ 1 := by
    rcases hp with ⟨he,he'⟩ | ⟨he,_,he'⟩
    · rw [he,norm_zero]; constructor <;> linarith
    · exact ⟨he'.le,he.le⟩
  have hu : ‖u‖ ≤ η := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a.ψ_bounds ..)).trans (b.small z)
  have heq : expand δ (a.p i) (z+u) = b.Φ i.val x := by
    let A := affine b.δpos.le (a.p i)
    have h : b.Q i.castSucc z = A.symm (b.Φ i.val x) := (b.transport i x).1
    rw [b.value,Fin.val_castSucc] at h
    exact (congrArg A h).trans (A.apply_symm_apply _)
  have hd := b.δpos
  have hh : ‖b.Φ i.val x-z‖ ≤ 8*δ := by
    rw [← heq,expand,show (1+δ) • (z+u) - (4*δ) • a.p i - z =
        δ • z + (1+δ) • u - (4*δ) • a.p i by module]
    apply (norm_sub_le ..).trans
    apply (add_le_add_left (norm_add_le ..) _).trans
    rw [norm_smul δ z,norm_smul (1+δ) u,norm_smul (4*δ) (a.p i),Real.norm_of_nonneg hd.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1+δ), Real.norm_of_nonneg (by positivity : 0 ≤ 4*δ)]
    have h1 := mul_le_mul_of_nonneg_left hz.1 hd.le
    have h2 := mul_le_mul (show 1+δ ≤ 2 by linarith [b.δsmall]) hu
      (norm_nonneg _) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ 4*δ by positivity)
    linarith [b.ηsmall]
  have hy := b.product_motion i.val i.isLt.le x
  have hy' : 2*(i.val:ℝ)*η ≤ 2*a.m*δ := by
    have hn := b.ηpos
    have hle : η ≤ δ := by linarith [b.ηsmall]
    have hi : (i.val:ℝ) ≤ a.m := by exact_mod_cast i.isLt.le
    gcongr
  rw [norm_sub_rev] at hh
  change ‖z-x‖ ≤ _
  rw [← sub_add_sub_cancel z (b.Φ i.val x) x]
  apply (norm_add_le ..).trans
  linarith

lemma weight_motion {L : ℝ} (hl : 0 ≤ L)
    (hρ : ∀ i x y, a.ρ i x ≤ a.ρ i y + L * ‖x-y‖) (i : Fin a.m) (x : X) :
    a.ρ i (b.T i x) ≤ a.ρ i x + (L*(2*a.m+8))*δ := by
  by_cases hm : a.ρ i (b.T i x) = 0
  · rw [hm]
    exact add_nonneg (a.nonneg i x) (by have := b.δpos; positivity)
  apply (hρ ..).trans
  rw [mul_assoc L]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b.T_motion i x hm) hl)

lemma top_Q (j : Fin (a.m+1)) (x v : X) :
    ‖v‖ ≤ 2 * ‖fderiv ℝ (b.Q j) x v‖ := by
  let f := a.ψ j.val • g
  have hf : ContDiff ℝ ∞ f := (a.ψ_contDiff _).smul b.smooth
  have e : ⇑(b.Q j) = id + f := funext (b.value j)
  rw [e, ((hasFDerivAt_id x).add ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv,
    add_apply,ContinuousLinearMap.id_apply]
  have he : ‖fderiv ℝ f x v‖ ≤ 1/2 * ‖v‖ :=
    (fderiv ℝ f x).le_of_opNorm_le ((b.diff j x).trans b.εsmall) v
  have h := norm_sub_le (v+fderiv ℝ f x v) (fderiv ℝ f x v)
  rw [add_sub_cancel_right] at h
  linarith

include b in
lemma top_cutoff (i : Fin a.m) (x : X) : ‖fderiv ℝ (a.ρ i • g) x‖ ≤ 2*ε := by
  have e : a.ρ i • g = a.ψ (i.val+1) • g - a.ψ i.val • g := by
    funext y
    simp [a.ψ_step,add_smul]
  have hc (j : ℕ) : ContDiff ℝ ∞ (a.ψ j • g) := (a.ψ_contDiff j).smul b.smooth
  rw [e,(((hc (i.val+1)).differentiable (by simp) x).hasFDerivAt.sub
    ((hc i.val).differentiable (by simp) x).hasFDerivAt).fderiv,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (b.diff i.succ x) (b.diff i.castSucc x))

end Data
end HaefligerThurston.Factor.Geometry
