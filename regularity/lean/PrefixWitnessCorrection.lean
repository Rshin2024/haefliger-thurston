import PrefixWitnessBand
/-!
# Correcting a short central truncation while retaining final precision

The ordinary bound on the numerator is at the *short* precision c.
The individual outliers retain exponent N-a for the *final* precision N.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Witness
open Finset
variable {K E : Type} [NormedAddCommGroup K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N a b c : ℕ} {t H h R B : ℝ} {k : K} {X Y : Series K E}

def compensate (t : ℝ) (c : ℕ) (X Y : Series K E) (k : K) :=
  (t^c)⁻¹ • (body t c X k - body t c Y k)

def sectionAt (t : ℝ) (c : ℕ) (X Y : Series K E) : Series K E :=
  fun a => if a=c then compensate t c X Y else Y a

omit [NormedAddCommGroup K] in
lemma corrected (ht : 0<t) (hc : 1 ≤ c) (X Y : Series K E) (k : K) :
    body t (c+1) (sectionAt t c X Y) k = body t c X k := by
  rw [body, sum_Ico_succ_top hc]
  have e : (∑ i ∈ Ico 1 c, t^i • sectionAt t c X Y i k) = body t c Y k := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [sectionAt,ite_eq_right (mem_Ico.mp hj).2.ne]
  rw [e,sectionAt,ite_eq_left rfl,compensate,smul_inv_smul₀ (pow_pos ht _).ne',add_sub_cancel]

lemma compensation (ht : 0<t) (hr : 0≤R) (hH : 0≤H) (hh : 0≤h) (hc : c ≤ N)
    (u : Fits t H h R N c X) (v : Fits t H h R N c Y)
    (he : ∀ k, ‖body t c X k - body t c Y k‖ ≤ t^c*R) :
    Cut t H h ((1+2*c)*R) N c (compensate t c X Y) := by
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · have e : ‖compensate t c X Y k‖ ≤ R := by
      unfold compensate;simpa using divide ht (le_refl c) (he k)
    exact e.trans (le_mul_of_one_le_left hr (by simp))
  · apply divide ht hc
    apply (norm_sub_le _ _).trans
    apply (add_le_add (u.tail ht hr hh hc hk) (v.tail ht hr hh hc hk)).trans
    have h0 : 0 ≤ t^N*R := by positivity
    linarith
  · have hh' := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le c 1)) hH).trans_lt hk
    rw [compensate,u.clear hH hh',v.clear hH hh',sub_self,smul_zero]

omit [NormedSpace ℝ E] in
lemma Cut.enlarge {Z : K → E} (ht : 0≤t) (e : R ≤ B) (u : Cut t H h R N a Z) :
    Cut t H h B N a Z :=
  ⟨fun k => (u.1 k).trans e,
   fun k h => (u.2.1 k h).trans (mul_le_mul_of_nonneg_left e (pow_nonneg ht _)),u.2.2⟩

theorem section_fit (ht : 0<t) (hr : 0≤R) (hH : 0≤H) (hh : 0≤h) (hc : c ≤ N)
    (u : Fits t H h R N c X) (v : Fits t H h R N c Y)
    (he : ∀ k, ‖body t c X k - body t c Y k‖ ≤ t^c*R) :
    Fits t H h ((1+2*c)*R) N (c+1) (sectionAt t c X Y) := by
  intro j hj
  rw [sectionAt]
  split
  next e => subst j; exact compensation ht hr hH hh hc u v he
  next e =>
    rw [mem_Ico] at hj
    exact Cut.enlarge ht.le (le_mul_of_one_le_left hr (by simp))
      (v _ (mem_Ico.mpr ⟨hj.1,by omega⟩))

omit [NormedSpace ℝ E] in
/-- The numerical implication used in the convolution of two individual
Fourier coefficients. A large output frequency forces one factor to supply
the required small power, regardless of cancellation of frequencies. -/
lemma pair_tail {x y : K} {U V : K → E} (ht : 0≤t) (ht' : t ≤ 1)
    (hR : 0≤R) (hB : 0≤B) (u : Cut t H h R N a U) (v : Cut t H h B N b V)
    (e : (a+b:ℕ)*h < ‖x+y‖) :
    ‖U x‖*‖V y‖ ≤ t^(N-(a+b)) * (R*B) := by
  by_cases hx : a*h < ‖x‖
  · apply (mul_le_mul (u.2.1 _ hx) (v.1 _) (norm_nonneg _) (by positivity)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' (by omega)) (by positivity)
  have hy : b*h < ‖y‖ := by
    rw [Nat.cast_add,add_mul] at e
    linarith [norm_add_le x y]
  apply (mul_le_mul (u.1 _) (v.2.1 _ hy) (norm_nonneg _) hR).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' (by omega)) (by positivity)

end HaefligerThurston.Prefix.Witness
