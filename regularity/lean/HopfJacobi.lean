import HopfSymbol

/-!
# Hall–Witt gives the Lie cocycle identity on each weight quotient
-/

noncomputable section
namespace HaefligerThurston.Hopf.Positive
open WeightedCE WeightedCE.Grading Band Local Local.Integral
open scoped commutatorElement IsMulCommutative

variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [Group H]
  {D : Grading L} {a N : ℤ} {ha : 0 ≤ a} {ts : Terms}
  (P : Positive ts D N ha H)
  {i j k m : ℕ} {x y z : D.Slice a N ha} {u v w : Extension H}


lemma value_zero (y : D.Slice a N ha) (m : ℕ) : P.value m 0 y = 0 := by
  have h := P.value_add (i:=m+1) (by omega) le_rfl (by omega : m ≤ m+1+1)
    (ord.zero _) (ord.zero _) (P.all_first (P.up y))
  rw [P.log_up, zero_add] at h
  exact add_left_cancel (show P.value m 0 y + P.value m 0 y = P.value m 0 y + 0 by
    rw [← h,add_zero])

lemma zero_value (x : D.Slice a N ha) (m : ℕ) : P.value m x 0 = 0 := by
  rw [P.value_skew le_rfl (by omega : 1 ≤ m+1) (by omega : m ≤ 1+(m+1))
    (ord.first P.pos x) (ord.zero _),P.value_zero,neg_zero]

lemma value_neg (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m ≤ i+j) (hx : ord i x) (hy : ord j y) :
    P.value m (-x) y = -P.value m x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← P.value_add hi hj hm hx.neg hx hy,neg_add_cancel,P.value_zero]

lemma hall_term (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hm : m ≤ i+j+k)
    (hx : ord i x) (hy : ord j y) (hz : ord k z) :
    let A := P.π m (P.up x)
    let B := P.π m (P.up y)
    let C := P.π m (P.up z)
    A * ⁅⁅A⁻¹,B⁆,C⁆ * A⁻¹ = P.read (-P.value m ⁅x,y⁆ z) := by
  dsimp only
  have hij : 1 ≤ i+j := by omega
  have e : ⁅⁅(P.π m (P.up x))⁻¹,P.π m (P.up y)⁆,P.π m (P.up z)⁆ =
      P.pair m (-⁅x,y⁆) z := by
    rw [← map_inv, ← map_commutatorElement, ← P.pair_log,
      P.log_comm,P.log_inv,P.log_up,P.log_up,P.log_up]
    refine P.pair_same_left hk hm ?_ hz
    rw [← neg_lie]
    exact commLog_ord P.pos P.norm hx.neg hy
  rw [e, Subgroup.mem_center_iff.mp (P.pair_center hij hk hm (hx.br hy).neg hz),
    mul_inv_cancel_right, ← P.value_neg hij hk hm (hx.br hy) hz,
    P.read_value hij hk hm (hx.br hy).neg hz]

lemma cyclic (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hm : m ≤ i+j+k)
    (hx : ord i x) (hy : ord j y) (hz : ord k z) :
    P.value m ⁅x,y⁆ z + P.value m ⁅z,x⁆ y + P.value m ⁅y,z⁆ x = 0 := by
  have e := conj_commutatorElement_left_commutatorElement_mul
    (P.π m (P.up x)) (P.π m (P.up y)) (P.π m (P.up z))
  have pack (r a b c : P.Quot m) : r * a * b * c = r * (a * b * c) := by group
  rw [P.hall_term hi hj hk hm hx hy hz, pack _ (P.π m (P.up z)),
    P.hall_term hk hi hj (by omega : m ≤ k+i+j) hz hx hy,
    pack _ (P.π m (P.up y)), P.hall_term hj hk hi (by omega : m ≤ j+k+i) hy hz hx,
    ← P.read_add, ← P.read_add, ← P.read_zero m] at e
  have h := P.read_inj e
  rwa [← neg_add, ← neg_add, neg_eq_zero] at h

end HaefligerThurston.Hopf.Positive
