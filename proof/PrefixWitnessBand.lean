import PrefixWitness
/-!
# Quantitative checks of the single-band logarithm encoding

The input W is the result of the projected differential logarithm.
The error hypothesis is per Fourier coefficient. All conclusions hold
for arbitrary independent previous witnesses.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Witness
open Finset
variable {K E : Type} [NormedAddCommGroup K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N a c : ℕ} {t H h R B : ℝ} {k : K} {X : Series K E} {W V : K → E}

lemma divide {v : E} (ht : 0<t) (ha : a ≤ N) (hv : ‖v‖ ≤ t^N * R) :
    ‖(t^a)⁻¹ • v‖ ≤ t^(N-a)*R := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos ht a))]
  apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
  conv_lhs => arg 2; arg 1;rw [←Nat.add_sub_of_le ha, pow_add]
  rw [mul_assoc,inv_mul_cancel_left₀ (pow_pos ht _).ne']

lemma assign_close (ht : 0<t) (hr : 0 ≤ R) (ha : a ≤ N)
    (he : ∀ k, ‖W k-V k‖ ≤ t^N*R) (k : K) :
    ‖assign t H W a k - assign t H V a k‖ ≤ t^(N-a)*R := by
  rw [assign,assign]
  split
  · rw [←smul_sub];exact divide ht ha (he k)
  · rw [sub_self,norm_zero];positivity

lemma assign_bound (ht : 0<t) (ht' : t ≤ 1) (hr : 0 ≤ R) (hb : 0 ≤ B)
    (hH : 0 ≤ H) (hh : 0 ≤ h) (hx : Fits t H h R N N X)
    (he : ∀ k, ‖W k - body t N X k‖ ≤ t^N * B) :
    Fits t H (min H (N*h)) (B+N*R) N N (assign t H W) := by
  intro a ha
  have ha₁ := (mem_Ico.mp ha).1
  have ha₂ := (mem_Ico.mp ha).2.le
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · rw [assign]
    split
    next hk =>
      have hw := (norm_le_norm_sub_add (W k) _).trans
        (add_le_add (he k) (hx.shell ht ht' hr hH hk))
      have hw' : ‖W k‖ ≤ t^a * (B+N*R) := by
        apply hw.trans
        rw [mul_add,mul_left_comm (t^a) (N:ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one ht.le ht' ha₂) hb) le_rfl
      simpa using divide ht (le_refl a) hw'
    · rw [norm_zero];positivity
  · rw [assign]
    split
    next hs =>
      have hh' : (N:ℝ)*h < ‖k‖ := by
        have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast ha₁
        rw [min_eq_right (show (N:ℝ)*h ≤ H by
          by_contra! e;rw [min_eq_left e.le] at hk;exact hk.not_ge hs.1)] at hk
        exact (le_mul_of_one_le_left (by positivity) h₁).trans_lt hk
      apply divide ht ha₂
      apply (norm_le_norm_sub_add (W k) _).trans
      apply (add_le_add (he k) (hx.tail ht hr hh le_rfl hh')).trans
      exact le_of_eq (by ring)
    · rw [norm_zero];positivity
  · unfold assign
    exact ite_eq_right (fun e => hk.not_ge e.1)

lemma body_assign (ht : 0<t) (hN : 2 ≤ N) (hH : 0 ≤ H) (hk : ‖k‖ ≤ ((N-1:ℕ):ℝ)*H) :
    body t N (assign t H W) k = W k := by
  obtain ⟨a,ha,hs⟩ := band_exists hN hk
  unfold body
  rw [sum_eq_single_of_mem a ha]
  · rw [assign,ite_eq_left hs,smul_inv_smul₀ (pow_pos ht _).ne']
  · intro b hb hne
    rw [assign,ite_eq_right (show ¬ Band H b k from
      fun e => hne (e.unique hH (mem_Ico.mp hb).1 (mem_Ico.mp ha).1 hs)),smul_zero]

theorem reconstructed (ht : 0<t) (hN : 2 ≤ N) (hH : 0 ≤ H) (hb : 0 ≤ B)
    (hx : Fits t H h R N N X) (he : ∀ k, ‖W k - body t N X k‖ ≤ t^N * B) (k : K) :
    ‖body t N (assign t H W) k - body t N X k‖ ≤ t^N * B := by
  by_cases hk : ‖k‖ ≤ ((N-1:ℕ):ℝ)*H
  · rw [body_assign ht hN hH hk];exact he k
  · have h0 : body t N (assign t H W) k = 0 := by
      apply sum_eq_zero
      intro a ha
      have h := (mem_Ico.mp ha).2
      have e : ¬Band H a k := fun b =>
        hk (b.1.trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (show a ≤ N-1 by omega)) hH))
      rw [assign,ite_eq_right e,smul_zero]
    rw [h0,hx.clear hH (lt_of_not_ge hk),sub_self,norm_zero];positivity

end HaefligerThurston.Prefix.Witness
