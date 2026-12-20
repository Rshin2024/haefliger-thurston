import TameCommon
import RapidInverse

/-! A linear inverse bound in the scaled norm, obtained by absorbing
the one occurrence of the highest derivative of the inverse. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {t a b : ℝ} {n : ℕ} {g : Diff E}

def height (t : ℝ) (n : ℕ) (g : Diff E) :=
  ⨆ j : Fin (n+1), t^j.val * jet (move g) (j.val+1)

lemma height_spec (ht : 0 < t) (n : ℕ) (g : Diff E) :
    Scaled t (fderiv ℝ (move g)) n (height t n g) := by
  have e : BoundedJets (move g) := bounded g
  intro i hi x
  rw [norm_iteratedFDeriv_fderiv]
  apply (mul_le_mul_of_nonneg_left (e.le _ x) (pow_nonneg ht.le i)).trans
  let f := fun j : Fin (n+1) => t^j.val * jet (move g) (j.val+1)
  exact le_ciSup (f:=f) (Set.finite_range _).bddAbove ⟨i,by omega⟩

omit [ProperSpace E] in
lemma height_le (ht : 0 < t) (h : Scaled t (fderiv ℝ (move g)) n a) :
    height t n g ≤ a := by
  apply ciSup_le
  intro i
  rw [mul_comm]
  apply (le_div_iff₀ (pow_pos ht i.val)).mp
  apply ciSup_le
  intro x
  rw [le_div_iff₀ (pow_pos ht _),mul_comm,←norm_iteratedFDeriv_fderiv]
  exact h _ (Nat.le_of_lt_succ i.isLt) x

def invFee (n : ℕ) := 2^n * chain n * 2^n
def invCost (n : ℕ) := 2 * invFee n

lemma chain_mono : Monotone chain := by
  apply monotone_nat_of_le_succ
  intro n
  rw [chain]
  exact le_mul_of_one_le_left (zero_le_one.trans (chain_ge _)) (one_le_pow₀ (by norm_num))

lemma invCost_mono : Monotone invCost := by
  intro i j hij
  have h := chain_ge j
  have a := chain_ge i
  unfold invCost invFee
  gcongr <;> first | exact chain_mono hij | norm_num

lemma invCost_ge (n : ℕ) : 1 ≤ invCost n := by
  have h := chain_ge n
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h)
      (one_le_pow₀ (by norm_num)))

lemma absorb {A z : ℝ} (k : 2*A ≤ 1) (hz : 0 ≤ z) (h : z ≤ A * (z+1)) :
    z ≤ 2*A := by linarith [mul_le_mul_of_nonneg_right k hz]

theorem absorb_d (ht : 0 < t) (p : Bound t n g a) (k : invCost n * a ≤ 1)
    (q : ∀ i < n, ∀ x, t ^ i * ‖iteratedFDeriv ℝ i (fderiv ℝ (act g⁻¹)) x‖ ≤ 2) :
    Scaled t (fderiv ℝ (move g⁻¹)) n (invCost n * a) := by
  have hd := (smooth_move g).fderiv_right (m:=∞) (by simp)
  have h := p.higher.compose ht hd (smooth g⁻¹) (by norm_num) q
  have hu := (smooth g⁻¹).fderiv_right (m:=∞) (by simp)
  have r := height_spec ht n g⁻¹
  have v := h.pair ht.le (hd.comp (smooth g⁻¹)) hu (r.act ht.le)
  have e : height t n g⁻¹ ≤ invFee n * a * (height t n g⁻¹+1) := by
    apply height_le ht
    intro i hi x
    rw [inverse_d,iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
    exact (v i hi x).trans_eq (by unfold invFee;ring)
  rw [invCost,mul_assoc] at k ⊢
  exact r.mono le_rfl (absorb k r.nonneg e)

theorem Bound.inverse (ht : 0 < t) (p : Bound t n g a) (k : invCost n * a ≤ 1) :
    Bound t n g⁻¹ (invCost n * a) := by
  have ha := p.nn
  induction n with
  | zero =>
    refine ⟨?_,absorb_d ht p k (by intro i e;omega)⟩
    intro x
    rw [inverse_move,Pi.neg_apply,norm_neg]
    exact (p.value _).trans (le_mul_of_one_le_left ha (invCost_ge _))
  | succ n ih =>
    have hh := mul_le_mul_of_nonneg_right (invCost_mono (Nat.le_succ n)) ha
    have b := ih (p.mono (Nat.le_succ _) le_rfl) (hh.trans k)
    have e := (b.higher.act ht.le).mono le_rfl (by linarith : invCost n * a + 1 ≤ 2)
    exact ⟨fun x => (b.value x).trans hh,absorb_d ht p k (fun i h => e i (by omega))⟩

end HaefligerThurston.Tame
