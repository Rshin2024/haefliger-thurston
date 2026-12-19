import EvaluationInterpolation
/-!
# A nonstationary phase denominator with a linear derivative exponent

A ≥ 1 bounds the gradient and the reciprocal of its minimum norm up to
a fixed factor. H ≥ 1 bounds the price of one more derivative. Passing
to the normalized gradient costs A^4 per additional derivative, even when
the derivatives have mixed coordinate directions.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open Evaluation Smooth
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Space ι}
    {f g : Fun ι} {H A K B : ℝ} {m r : ℕ}

lemma expand (h : At H m 0 B f x) (hp : 0 ≤ H) (he : H ≤ A) : At A m 0 B f x := by
  intro l hl
  exact (h l hl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he _) h.nn)

def qprice (K : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 4
  | m+1 => qprice K r m + (4*2^r*K) * qprice K r m

lemma qprice_ge (h : 0 ≤ K) (r m : ℕ) : 4 ≤ qprice K r m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [qprice]
    have : 0 ≤ qprice K r m := by linarith
    exact ih.trans (le_add_of_nonneg_right (by positivity))

lemma scale_le (hA : 1 ≤ A) (hH : 1 ≤ H) : H ≤ A^4*H :=
  le_mul_of_one_le_left (zero_le_one.trans hH) (one_le_pow₀ hA)

lemma save (hA : 1 ≤ A) (hH : 1 ≤ H) {j k : ℕ} (hj : 0 < j) :
    A^4*H^j*(A^4*H)^k ≤ (A^4*H)^(j+k) := by
  rw [pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ hA) hj.ne') (by positivity)

lemma reciprocal (hA : 1 ≤ A) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (hf : At H r 0 (K*A^2) f x) (he : f*g=1) (hg : |value x g| ≤ 4*A^2)
    (hm : m ≤ r) : At (A^4*H) m 0 (qprice K r m * A^2) g x := by
  induction m with
  | zero =>
    intro l hl
    have h : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [h,jet_nil,qprice,List.length_nil,Nat.zero_sub,pow_zero,mul_one]
    exact hg
  | succ m ih =>
    have prev := ih (by omega)
    have hq := qprice_ge hK r m
    have hq' : 0 ≤ qprice K r m := by linarith
    let S := A^4*H
    have hs : 0 ≤ S := by unfold S;positivity
    intro l hl
    rw [Nat.sub_zero,qprice]
    by_cases e : l.length ≤ m
    · have a := prev l e
      rw [Nat.sub_zero] at a
      exact a.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
        (by positivity))
    have el : jet (f*g) x l = 0 := by
      rw [he]
      cases l with
      | nil => simp at e
      | cons i l =>
        rw [jet_cons,Derivation.map_one_eq_zero]
        simp [jet]
    have upper (a b : List ι) (hab : a.length+b.length=l.length) (ha : 0<a.length) :
        |jet f x a * jet g x b| ≤ K * qprice K r m * S^l.length := by
      have u := hf a (by omega)
      have v := prev b (by omega)
      rw [Nat.sub_zero] at u v
      rw [abs_mul]
      apply (mul_le_mul u v (abs_nonneg _) (by positivity)).trans
      have ho := mul_le_mul_of_nonneg_left (save (k:=b.length) hA hH ha)
        (show 0 ≤ K * qprice K r m by positivity)
      rw [hab] at ho
      unfold S
      exact le_trans (le_of_eq (by ring)) ho
    have htail := jet_mul_tail (by positivity) upper
    rw [el,zero_sub,abs_neg] at htail
    have hx : value x g * (value x f * jet g x l) = jet g x l := by
      rw [←mul_assoc,mul_comm (value x g),←map_mul,he,map_one,one_mul]
    have hh : |value x f * jet g x l| ≤ 2^r * (K*qprice K r m*S^l.length) :=
      htail.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity))
    rw [←hx,abs_mul]
    apply (mul_le_mul hg hh (abs_nonneg _) (by positivity)).trans
    have nn : 0 ≤ qprice K r m * A^2 * S^l.length := by positivity
    change _ ≤ _ * S^l.length
    linarith

def square (p : ι → Fun ι) : Fun ι := ∑ i, p i * p i

def Nonzero (p : ι → Fun ι) := ∀ x, value x (square p) ≠ 0

def reciprocalFun (p : ι → Fun ι) (h : Nonzero p) : Fun ι :=
  ⟨(square p).val⁻¹, (smooth (square p)).inv h⟩

omit [DecidableEq ι] in
lemma reciprocal_eq (p : ι → Fun ι) (h : Nonzero p) : square p * reciprocalFun p h = 1 := by
  apply Subtype.ext;funext y
  exact mul_inv_cancel₀ (h y)

def direction (p : ι → Fun ι) (h : Nonzero p) (i : ι) :=
  p i * reciprocalFun p h

omit [DecidableEq ι] in
lemma normalized (p : ι → Fun ι) (h : Nonzero p) :
    ∑ i, direction p h i * p i = 1 := by
  rw [←reciprocal_eq p h,square,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_right_comm _ _ _

def cost (ι : Type) [Fintype ι] (r : ℕ) := (Fintype.card ι:ℝ)*2^r
def price (ι : Type) [Fintype ι] (r : ℕ) := 2^r*qprice (cost ι r) r r

theorem direction_bound {p : ι → Fun ι} (h : Nonzero p)
    (hA : 1 ≤ A) (hH : 1 ≤ H) (hp : ∀ i, At H r 0 A (p i) x)
    (hs : (4*A^2)⁻¹ ≤ value x (square p)) (i : ι) :
    At (A^4*H) r 0 (price ι r * A^3) (direction p h i) x := by
  have hk : 0 ≤ cost ι r := by unfold cost;positivity
  have hq : At H r 0 (cost ι r * A^2) (square p) x := by
    have e := At.sum (s:=Finset.univ) (fun i _ => (hp i).mul (hp i) hH)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,←sq] at e
    exact e
  have h₁ : 0 < value x (square p) := lt_of_lt_of_le (by positivity) hs
  have hv : |value x (reciprocalFun p h)| ≤ 4*A^2 := by
    change |(value x (square p))⁻¹| ≤ _
    rw [abs_of_pos (inv_pos.mpr h₁)]
    exact (inv_le_inv₀ h₁ (by positivity : 0 < (4*A^2)⁻¹)).mpr hs |>.trans_eq (inv_inv _)
  have u := reciprocal hA hH hk hq (reciprocal_eq p h) hv le_rfl
  have v := expand (hp i) (by positivity) (scale_le hA hH)
  have e := v.mul u (hH.trans (scale_le hA hH))
  rw [show 2^r * (A*(qprice (cost ι r) r r * A^2)) = price ι r * A^3 by unfold price; ring] at e
  exact e

end HaefligerThurston.Prefix.Phase
