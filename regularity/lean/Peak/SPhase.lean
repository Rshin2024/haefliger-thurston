import Peak.SBase
import Peak.WSInterface
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Uniform colors and four phases give a conditional tone law in each frequency band. -/
noncomputable section
namespace Peak

private def sAngle (j : Fin 4) : ℝ :=
  if j = 0 then 0 else if j = 1 then Real.pi / 2 else
    if j = 2 then Real.pi else -(Real.pi / 2)

private lemma sPhaseMean (x : ℝ) : (∑ j, Real.cos (x + sAngle j)) = 0 := by
  rw [Fin.sum_univ_four]
  change Real.cos (x + 0) + Real.cos (x + Real.pi / 2) + Real.cos (x + Real.pi) +
    Real.cos (x + -(Real.pi / 2)) = 0
  rw [add_zero, Real.cos_add_pi_div_two, Real.cos_add_pi, ← sub_eq_add_neg x (Real.pi / 2),
    Real.cos_sub_pi_div_two]
  ring

private lemma sPhasePair (x y : ℝ) :
    (∑ j, Real.cos (x + sAngle j) * Real.cos (y + sAngle j)) = 2 * Real.cos (x - y) := by
  rw [Fin.sum_univ_four]
  change Real.cos (x + 0) * Real.cos (y + 0) +
    Real.cos (x + Real.pi / 2) * Real.cos (y + Real.pi / 2) +
    Real.cos (x + Real.pi) * Real.cos (y + Real.pi) +
    Real.cos (x + -(Real.pi / 2)) * Real.cos (y + -(Real.pi / 2)) = _
  rw [add_zero, add_zero, Real.cos_add_pi_div_two, Real.cos_add_pi_div_two,
    Real.cos_add_pi, Real.cos_add_pi, ← sub_eq_add_neg x (Real.pi / 2),
    ← sub_eq_add_neg y (Real.pi / 2),
    Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_sub x y]
  ring

variable {d : Shape} {n : ℕ} {α : Type}

private def sPhaseTone (θ : α → SDir d) (ρ : Fin n → α → ℝ)
    (k : Fin n) (a : α × Fin d.p × Fin 4) : Tone d :=
  ⟨a.2.1, (θ a.1).val, ρ k a.1, sAngle a.2.2, k.val⟩

private lemma sPhaseValid (θ : α → SDir d) (ρ : Fin n → α → ℝ)
    (hv : ∀ k b, band n k.val ≤ ρ k b ∧ ρ k b ≤ 2 * band n k.val)
    (k : Fin n) (a : α × Fin d.p × Fin 4) :
    Valid n (sPhaseTone θ ρ k a) := by
  obtain ⟨lo, hi⟩ := hv k a.1
  refine ⟨sDir_unit (θ a.1), le_trans ?_ lo, le_trans hi ?_, k.isLt, lo, hi⟩
  · exact le_mul_of_one_le_right (by unfold wh; positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  · have hk : wh k.val ≤ wh n := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k.isLt.le
    calc
      _ ≤ 2 * (wh n ^ 10 * wh n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk (by unfold wh; positivity)) (by norm_num)
      _ = 2 * wh n ^ 11 := by rw [← pow_succ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold wh; positivity)

variable [Fintype α]

private lemma sPhaseZero (θ : α → SDir d) (ρ : Fin n → α → ℝ)
    (k : Fin n) (i : Fin d.p) (y : E d) (F : E d → ℝ) :
    avg (fun a => (sPhaseTone θ ρ k a).eval i y * F (sPhaseTone θ ρ k a).θ) = 0 := by
  unfold avg
  rw [Fintype.sum_prod_type]
  refine div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero fun a _ => ?_))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : i = j <;>
    simp [sPhaseTone, Tone.eval, hj, ← Finset.sum_mul, sPhaseMean]

/-- The conditional covariance is the Fourier average with weight 1/(2p). -/
private lemma sPhaseCov (θ : α → SDir d) (ρ : Fin n → α → ℝ)
    (k : Fin n) (i : Fin d.p) (x y : E d) (F : E d → ℝ) :
    avg (fun a => (sPhaseTone θ ρ k a).eval i x * (sPhaseTone θ ρ k a).eval i y *
      F (sPhaseTone θ ρ k a).θ) =
    avg (fun u => Real.cos (ρ k u * inner ℝ (θ u).val (x-y)) * F (θ u).val) /
      (2 * (d.p : ℝ)) := by
  have hs : ∀ u : α, (∑ b : Fin d.p × Fin 4,
      (sPhaseTone θ ρ k (u,b)).eval i x * (sPhaseTone θ ρ k (u,b)).eval i y *
        F (sPhaseTone θ ρ k (u,b)).θ) =
      2 * (Real.cos (ρ k u * inner ℝ (θ u).val (x-y)) * F (θ u).val) := by
    intro u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [sPhaseTone, Tone.eval, ← Finset.sum_mul, sPhasePair,
        inner_sub_right, mul_sub]
      ring
    · intro j _ hj
      simp [sPhaseTone, Tone.eval, Ne.symm hj]
    · simp
  unfold avg
  rw [Fintype.sum_prod_type]
  simp_rw [hs]
  rw [← Finset.mul_sum]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    div_eq_mul_inv, mul_inv_rev]
  ring

private lemma sPhaseSq (θ : α → SDir d) (ρ : Fin n → α → ℝ)
    (k : Fin n) (i : Fin d.p) (y : E d) (F : E d → ℝ) :
    avg (fun a => ((sPhaseTone θ ρ k a).eval i y)^2 * F (sPhaseTone θ ρ k a).θ) =
    avg (fun u => F (θ u).val) / (2 * (d.p : ℝ)) := by
  simpa only [sq, sub_self, inner_zero_right, mul_zero, Real.cos_zero, one_mul] using
    sPhaseCov θ ρ k i y y F

private lemma sPhaseMixed (θ : α → SDir d) (ρ : Fin n → α → ℝ)
    (k : Fin n) {i j : Fin d.p} (hij : i ≠ j) (x y : E d) (F : E d → ℝ) :
    avg (fun a => (sPhaseTone θ ρ k a).eval i x * (sPhaseTone θ ρ k a).eval j y *
      F (sPhaseTone θ ρ k a).θ) = 0 := by
  unfold avg
  refine div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero fun a _ => ?_))
  by_cases h : i = a.2.1
  · have h' : j ≠ a.2.1 := by rw [← h]; exact Ne.symm hij
    simp [sPhaseTone, Tone.eval, h']
  · simp [sPhaseTone, Tone.eval, h]

variable [Nonempty α]

private lemma sPhaseAngular (θ : α → SDir d) (ρ : Fin n → α → ℝ)
    (k : Fin n) (F : E d → ℝ) :
    avg (fun a => F (sPhaseTone θ ρ k a).θ) = avg (fun u => F (θ u).val) := by
  have hp : (d.p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d.p
  have ha : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [sPhaseTone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  field_simp

theorem s_phase_law {d : Shape} {n : ℕ} {C η : ℝ} {α : Type} [Fintype α] [Nonempty α]
    (θ : α → SDir d) (ρ : Fin n → α → ℝ) (he : 0 < η)
    (hv : ∀ k b, band n k.val ≤ ρ k b ∧ ρ k b ≤ 2 * band n k.val)
    (hp : ∀ A : Matrix d, MatOK C A →
      |avg (fun a => sPower A (θ a).val) - A.det⁻¹| ≤ η)
    (hf : ∀ A D : Matrix d, MatOK C A → MatOK C D → ∀ z : E d, ‖z‖ ≤ C →
      avg (fun k : Fin n => if 1 ≤ band n k.val * ‖z‖ then
        |avg (fun a => Real.cos (ρ k a * inner ℝ (θ a).val z) *
          dot (ampT A (θ a).val) (ampT D (θ a).val))| else 0) ≤ η) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (u : Fin n → Ω → Tone d),
      ToneLaw n C η u := by
  have h₂ : (1:ℝ) ≤ 2 * d.p := by
    have hp' : (2:ℝ) ≤ d.p := by exact_mod_cast d.hp
    linarith
  have hpos := zero_lt_one.trans_le h₂
  refine ⟨α × Fin d.p × Fin 4, inferInstance, inferInstance, sPhaseTone θ ρ,
    sPhaseValid θ ρ hv, fun _ _ => rfl, sPhaseZero θ ρ, ?_, ?_, ?_, ?_⟩
  · intro k i y
    have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa [avg, hn] using sPhaseSq θ ρ k i y (fun _ => 1)
  · intro k A hA
    rw [sPhaseAngular θ ρ k (fun z => ‖dual (trans A z)‖ ^ d.n)]
    exact hp A hA
  · intro k i y A hA
    rw [sPhaseSq θ ρ k i y (fun z => ‖dual (trans A z)‖ ^ d.n),
      ← div_eq_inv_mul, ← sub_div, abs_div, abs_of_pos hpos]
    exact (div_le_self (abs_nonneg _) h₂).trans (hp A hA)
  · intro i j A D hA hD x y hxy
    let F := fun z : E d => dot (ampT A z) (ampT D z)
    by_cases hij : i = j
    · subst j
      rw [dist_eq_norm] at hxy ⊢
      refine le_trans ?_ (hf A D hA hD (x-y) hxy)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro k _
      split
      · rw [sPhaseCov θ ρ k i x y F, abs_div, abs_of_pos hpos]
        exact div_le_self (abs_nonneg _) h₂
      · exact le_rfl
    · have hzero := fun k => sPhaseMixed θ ρ k hij x y (fun z => dot (ampT A z) (ampT D z))
      simp_rw [hzero]
      simpa [avg] using he.le

end Peak
