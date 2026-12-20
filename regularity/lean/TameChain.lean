import TameScaled

/-! A chain-rule estimate homogeneous in the length scale.
Only the derivatives through n of the inner function enter. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t a b : ℝ} {n : ℕ}

def chain : ℕ → ℝ
  | 0 => 1
  | n+1 => 2^n * chain n

lemma chain_ge (n : ℕ) : 1 ≤ chain n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ih

lemma compose_d {f : E → F} {g : E → E} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : fderiv ℝ (f ∘ g) =
    paired (fderiv ℝ f ∘ g) (fderiv ℝ g) := by
  funext x
  rw [fderiv_comp _ (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  rfl

lemma Scaled.compose (ht : 0 < t) {f : E → F} {g : E → E} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (p : Scaled t f n a) (hb : 1 ≤ b)
    (q : ∀ i < n, ∀ x, t ^ i * ‖iteratedFDeriv ℝ i (fderiv ℝ g) x‖ ≤ b) :
    Scaled t (f ∘ g) n (chain n * a * b^n) := by
  have ha := p.nonneg
  have hh := hg.fderiv_right (m:=∞) (by simp)
  induction n generalizing F a with
  | zero =>
    intro i hi x
    rw [show i = 0 by omega,pow_zero,one_mul,norm_iteratedFDeriv_zero,
      chain,pow_zero,one_mul,mul_one]
    exact p.val _
  | succ n ih =>
    have hd := hf.fderiv_right (m:=∞) (by simp)
    have h₁ := p.next ht
    have d := ih hd h₁ (fun i hi => q i (by omega)) h₁.nonneg
    have r := Scaled.pair ht.le (hd.comp hg) hh d (show Scaled t (fderiv ℝ g) n b from
      fun i hi => q i (by omega))
    intro i hi x
    cases i with
    | zero =>
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      apply (p.val _).trans
      exact (le_mul_of_one_le_left ha (chain_ge _)).trans
        (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans (chain_ge _)) ha)
          (one_le_pow₀ hb))
    | succ i =>
      rw [←norm_iteratedFDeriv_fderiv,compose_d hf hg,pow_succ',mul_assoc]
      apply (mul_le_mul_of_nonneg_left (r i (by omega) x) ht.le).trans
      rw [chain,pow_succ b]
      exact le_of_eq (by field_simp)

lemma Scaled.compose_d (ht : 0 < t) {f : E → F} {g : E → E} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (p : Scaled t (fderiv ℝ f) n a) (hb : 1 ≤ b)
    (q : Scaled t (fderiv ℝ g) n b) :
    Scaled t (fderiv ℝ (f ∘ g)) n (chain (n+1) * a * b^(n+1)) := by
  have hd := hf.fderiv_right (m:=∞) (by simp)
  have hh := hg.fderiv_right (m:=∞) (by simp)
  have e := p.compose ht hd hg hb (fun i hi => q i hi.le)
  rw [Tame.compose_d hf hg]
  exact (e.pair ht.le (hd.comp hg) hh q).mono le_rfl (le_of_eq (by rw [chain,pow_succ];ring))

lemma Scaled.act (ht : 0 ≤ t) {g : Diff E} (q : Scaled t (fderiv ℝ (move g)) n a) :
    Scaled t (fderiv ℝ (Rapid.act g)) n (a+1) := by
  have e : fderiv ℝ (Rapid.act g) = fderiv ℝ (move g) + (fun _ => ContinuousLinearMap.id ℝ E) := by
    funext x
    rw [move_plus,fderiv_add ((smooth_move g).differentiable (by simp) x)
      differentiableAt_id,fderiv_id]
    rfl
  rw [e]
  apply q.add ht ((smooth_move g).fderiv_right (by simp)) contDiff_const
  intro i _ x
  by_cases hi : i=0
  · rw [hi,pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne hi];simp

end HaefligerThurston.Tame
