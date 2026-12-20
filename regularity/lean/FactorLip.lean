import FactorMaps

/-!
# Lipschitz bounds for actual transport maps

The affine Lipschitz constants cancel in each conjugated fragment.
A single inverse affine factor remains in the transport map.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open Set Metric
open scoped ContDiff NNReal

variable {X : Type*} [NormedAddCommGroup X]

structure Lip (f : X → X) (L : ℝ) : Prop where
  nn : 0 ≤ L
  bound : ∀ x y, dist (f x) (f y) ≤ L * dist x y

namespace Lip
variable {f g : X → X} {L M : ℝ}

lemma mono (h : Lip f L) (hle : L ≤ M) : Lip f M :=
  ⟨h.nn.trans hle,fun x y => (h.bound x y).trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

lemma comp (h : Lip f L) (h' : Lip g M) : Lip (f ∘ g) (L*M) := by
  refine ⟨mul_nonneg h.nn h'.nn,?_⟩
  intro x y
  rw [mul_assoc]
  exact (h.bound _ _).trans (mul_le_mul_of_nonneg_left (h'.bound x y) h.nn)

lemma deriv [NormedSpace ℝ X] (h : Lip f L) (x : X) : ‖fderiv ℝ f x‖ ≤ L :=
  norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul (K := ⟨L,h.nn⟩) h.bound)

lemma perturb {Q : X ≃ₜ X} {u : X → X} {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hq : ∀ x, Q x = x+u x) (hu : Lip u ε) :
    Lip (⇑Q) (1+2*ε) ∧ Lip (⇑Q.symm) (1+2*ε) := by
  have h1 (x y : X) : (1-ε)*dist x y ≤ dist (Q x) (Q y) := by
    rw [hq x,hq y]
    have h := dist_sub_sub_le (x+u x) (u x) (y+u y) (u y)
    rw [add_sub_cancel_right,add_sub_cancel_right] at h
    linarith [hu.bound x y]
  have h2 : 1 ≤ (1+2*ε)*(1-ε) := by nlinarith
  refine ⟨⟨by positivity,?_⟩,⟨by positivity,?_⟩⟩
  · intro x y
    rw [hq x,hq y]
    apply (dist_add_add_le ..).trans
    linarith [hu.bound x y,mul_nonneg he (dist_nonneg (x := x) (y := y))]
  · intro x y
    have h := h1 (Q.symm x) (Q.symm y)
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at h
    apply le_trans (le_mul_of_one_le_left dist_nonneg h2)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

end Lip

variable [InnerProductSpace ℝ X]

lemma affine_lip {δ : ℝ} (hd : 0 ≤ δ) (p : X) :
    Lip (⇑(affine hd p)) (1+δ) ∧ Lip (⇑(affine hd p).symm) (1+δ)⁻¹ := by
  have hl : 0 < 1+δ := by positivity
  have he (x y : X) : dist (affine hd p x) (affine hd p y) = (1+δ)*dist x y := by
    change dist (expand δ p x) (expand δ p y) = _
    rw [expand,expand,dist_eq_norm,sub_sub_sub_cancel_right,← smul_sub,norm_smul,
      Real.norm_of_nonneg hl.le,dist_eq_norm]
  refine ⟨⟨hl.le,fun x y => (he x y).le⟩,⟨by positivity,?_⟩⟩
  intro x y
  have h := he ((affine hd p).symm x) ((affine hd p).symm y)
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at h
  rw [le_inv_mul_iff₀ hl]
  exact h.symm.le

namespace Data
variable {a : Atlas X} {δ η ε : ℝ} {g : X → X} (b : Data a δ η ε g)

lemma Q_lip (i : Fin (a.m+1)) : Lip (⇑(b.Q i)) (1+2*ε) ∧ Lip (⇑(b.Q i).symm) (1+2*ε) := by
  apply Lip.perturb b.εpos b.εsmall (u := a.ψ i.val • g) (b.value i)
  have hc : ContDiff ℝ ∞ (a.ψ i.val • g) := (a.ψ_contDiff _).smul b.smooth
  have h := lipschitzWith_of_nnnorm_fderiv_le (C := ⟨ε,b.εpos⟩)
    (hc.differentiable (by simp)) (fun x => (NNReal.coe_le_coe).mp (b.diff i x))
  exact ⟨b.εpos,h.dist_le_mul⟩

lemma global_affine (i : Fin a.m) :
    b.fragment i = ((affine b.δpos.le (a.p i)).symm.trans (b.G i)).trans
      (affine b.δpos.le (a.p i)) := by
  apply Homeomorph.ext
  intro x
  let A := affine b.δpos.le (a.p i)
  let z := (b.Q i.castSucc).symm (A.symm x)
  have hq : A (b.Q i.castSucc z) = x := by simp [z]
  have hh := (b.local_formula i).2 x
  apply hh.trans
  change x + (1+δ) • (a.ρ i z • g z) = A (b.Q i.succ z)
  change expand δ (a.p i) (b.Q i.castSucc z) = x at hq
  change x + (1+δ) • (a.ρ i z • g z) = expand δ (a.p i) (b.Q i.succ z)
  rw [← hq,b.value,b.value, Fin.val_castSucc, Fin.val_succ, a.ψ_step, expand, expand]
  module

lemma fragment_lip (i : Fin a.m) : Lip (⇑(b.fragment i)) ((1+2*ε)^2) ∧
    Lip (⇑(b.fragment i).symm) ((1+2*ε)^2) := by
  obtain ⟨ha,ha'⟩ := affine_lip b.δpos.le (a.p i)
  have he : (1+δ)*((1+2*ε)*((1+2*ε)*(1+δ)⁻¹)) = (1+2*ε)^2 := by
    have hd := b.δpos
    field_simp
  rw [b.global_affine]
  exact ⟨(ha.comp ((b.Q_lip i.succ).1.comp ((b.Q_lip i.castSucc).2.comp ha'))).mono he.le,
    (ha.comp ((b.Q_lip i.castSucc).1.comp ((b.Q_lip i.succ).2.comp ha'))).mono he.le⟩

lemma product_lip (j : ℕ) (hj : j ≤ a.m) : Lip (⇑(b.Φ j)) ((1+2*ε)^(2*j)) ∧
    Lip (⇑(b.Φ j).symm) ((1+2*ε)^(2*j)) := by
  induction j with
  | zero =>
    rw [mul_zero,pow_zero]
    exact ⟨⟨zero_le_one,fun _ _ => (one_mul _).symm.le⟩,
      ⟨zero_le_one,fun _ _ => (one_mul _).symm.le⟩⟩
  | succ j ih =>
    let i : Fin a.m := ⟨j,hj⟩
    obtain ⟨h,h'⟩ := ih (by omega)
    obtain ⟨hd,hd'⟩ := b.fragment_lip i
    have hh : b.Φ (j+1) = (b.Φ j).trans (b.fragment i) := b.step i
    rw [hh,Nat.mul_succ,pow_add]
    exact ⟨(hd.comp h).mono (mul_comm _ _).le,h'.comp hd'⟩

lemma T_lip (i : Fin a.m) :
    Lip (⇑(b.T i)) ((1+2*ε)^(2*i.val+1)/(1+δ)) ∧
    Lip (⇑(b.T i).symm) ((1+δ)*(1+2*ε)^(2*i.val+1)) := by
  obtain ⟨hq,hq'⟩ := b.Q_lip i.castSucc
  obtain ⟨ha,ha'⟩ := affine_lip b.δpos.le (a.p i)
  obtain ⟨hp,hp'⟩ := b.product_lip i.val i.isLt.le
  exact ⟨(hq'.comp (ha'.comp hp)).mono (le_of_eq (by rw [pow_succ]; ring)),
    (hp'.comp (ha.comp hq)).mono (le_of_eq (by rw [pow_succ]; ring))⟩

end Data
end HaefligerThurston.Factor.Geometry
