import TameBound

/-! All letters share a derivative length scale, chosen only from
the low and high bounds. This is useful even for arbitrarily long
words, where controlling the first derivative is essential. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid Real
open scoped ContDiff

def cost (n : ℕ) : ℝ := (2*8^n)^n * 2
lemma cost_ge (n : ℕ) : 1 ≤ cost n := one_le_mul_of_one_le_of_one_le
  (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))
  (by norm_num)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {t a M : ℝ} {n : ℕ} {g : Diff E}

lemma bound_at (ht : 0 < t) (lo : gauge g 1 ≤ a) (hi : gauge g (n+1)*t^n ≤ a) :
    Bound t n g (cost n * a) := by
  have ha := (gauge_nn g 1).trans lo
  have B : BoundedJets (move g) := bounded g
  refine ⟨fun x => ((gauge_size g 1 x).value.trans lo).trans
    (le_mul_of_one_le_left ha (cost_ge _)),?_⟩
  intro i e x
  rw [norm_iteratedFDeriv_fderiv,mul_comm]
  apply (mul_le_mul_of_nonneg_right (B.le _ x) (pow_nonneg ht.le i)).trans
  have u := interpolate B.next ((smooth_move g).fderiv_right (m:=∞) (by simp)) e ht
  rw [jet_next,jet_next,jet_next] at u
  apply u.trans
  have c : 0 ≤ jet (move g) (0+1)+jet (move g) (n+1)*t^n :=
    add_nonneg (B.nn _) (mul_nonneg (B.nn _) (by positivity))
  rw [cost,mul_assoc]
  apply mul_le_mul _ _ c (by positivity)
  · exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num))) e
  · have h := (gauge_size g 1).jet_le.trans lo
    have q := (mul_le_mul_of_nonneg_right (gauge_size g (n+1)).jet_le
      (pow_nonneg ht.le n)).trans hi
    change jet (move g) 1 + _ ≤ _
    linarith

theorem common (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (n : ℕ) (ha : 0 < a) (hm : a ≤ M) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ a ≤ M*t^n ∧
    ∀ g : Diff E, gauge g 1 ≤ a → gauge g (n+1) ≤ M → Bound t n g (cost n * a) := by
  by_cases hn : n=0
  · subst n
    refine ⟨1,zero_lt_one,le_rfl,by simpa using hm,fun g h _ => bound_at zero_lt_one h ?_⟩
    simpa using h
  have hp := ha.trans_le hm
  let t := (a/M) ^ (n:ℝ)⁻¹
  have ht : 0 < t := rpow_pos_of_pos (by positivity) _
  have eq : M*t^n = a := by
    rw [show t^n = a/M from rpow_inv_natCast_pow (by positivity) hn,mul_div_cancel₀ _ hp.ne']
  have hu : t ≤ 1 := rpow_le_one (by positivity) ((div_le_one hp).mpr hm) (by positivity)
  exact ⟨t,ht,hu,eq.ge,fun _ h k => bound_at ht h
    ((mul_le_mul_of_nonneg_right k (pow_nonneg ht.le n)).trans_eq eq)⟩

end HaefligerThurston.Tame
