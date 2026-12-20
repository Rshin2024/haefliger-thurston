import HopfFiltration

/-!
# The central pairing on one weight quotient

Modulo the next total weight, changing a lift or changing an input
by a term of strictly higher weight is invisible. The pairing on the
resulting layers is biadditive.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Positive
open WeightedCE WeightedCE.Grading Band Local Local.Integral
open scoped commutatorElement IsMulCommutative

variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [Group H]
  {D : Grading L} {a N : ℤ} {ha : 0 ≤ a} {ts : Terms}
  (P : Positive ts D N ha H)
  {i j k m : ℕ} {x y z : D.Slice a N ha} {u v w : Extension H}


lemma order_difference (h : ord i (P.log u - P.log v)) :
    ord i (P.log (v⁻¹*u)) := by
  have e : -P.log v - -P.log u ∈ layer D N ha i := by
    rw [neg_sub_neg]
    exact h
  have hm := P.stage.model.difference (stable D N ha i) e
  rw [P.stage.model.exp_neg, P.stage.model.exp_neg, inv_inv] at hm
  change (P.stage.exp (P.log v))⁻¹ * P.stage.exp (P.log u) ∈ _ at hm
  rw [P.exp_log,P.exp_log] at hm
  exact (P.mem_level _ i).mp hm

lemma same_left {u' : Extension H} (hj : 1 ≤ j) (hm : m ≤ i+j)
    (h : ord (i+1) (P.log u - P.log u')) (hv : ord j (P.log v)) :
    ⁅P.π m u,P.π m v⁆ = ⁅P.π m u',P.π m v⁆ := by
  have e := P.comm_deeper (m:=m) (by omega) hj (by omega) (P.order_difference h) hv
  rw [map_mul,map_inv] at e
  calc
    _ = ⁅P.π m u' * ((P.π m u')⁻¹ * P.π m u),P.π m v⁆ := by rw [mul_inv_cancel_left]
    _ = _ := by rw [commutatorElement_mul_left_eq_conj_mul,e,mul_one,mul_inv_cancel,one_mul]

lemma same_right {v' : Extension H} (hi : 1 ≤ i) (hm : m ≤ i+j)
    (hu : ord i (P.log u)) (h : ord (j+1) (P.log v - P.log v')) :
    ⁅P.π m u,P.π m v⁆ = ⁅P.π m u,P.π m v'⁆ := by
  rw [← commutatorElement_inv, P.same_left hi (by omega : m ≤ j+i) h hu,
    commutatorElement_inv]

def pair (m : ℕ) (x y : D.Slice a N ha) := ⁅P.π m (P.up x),P.π m (P.up y)⁆

lemma pair_log (m : ℕ) (u v : Extension H) :
    P.pair m (P.log u) (P.log v) = ⁅P.π m u,P.π m v⁆ := by
  rw [pair,← map_commutatorElement, P.up_comm,map_commutatorElement]

lemma order_up (hx : ord i x) : ord i (P.log (P.up x)) := by rw [P.log_up]; exact hx

lemma pair_center (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m ≤ i+j) (hx : ord i x) (hy : ord j y) :
    P.pair m x y ∈ Subgroup.center (P.Quot m) :=
  P.comm_center hi hj hm (P.order_up hx) (P.order_up hy)

lemma pair_same_left {x' : D.Slice a N ha} (hj : 1 ≤ j) (hm : m ≤ i+j)
    (h : ord (i+1) (x-x')) (hy : ord j y) : P.pair m x y = P.pair m x' y := by
  apply P.same_left hj hm _ (P.order_up hy)
  rw [P.log_up, P.log_up]
  exact h

lemma pair_same_right {y' : D.Slice a N ha} (hi : 1 ≤ i) (hm : m ≤ i+j)
    (hx : ord i x) (h : ord (j+1) (y-y')) : P.pair m x y = P.pair m x y' := by
  apply P.same_right hi hm (P.order_up hx)
  rw [P.log_up, P.log_up]
  exact h

lemma pair_skew (m : ℕ) (x y : D.Slice a N ha) : P.pair m x y = (P.pair m y x)⁻¹ :=
  (commutatorElement_inv _ _).symm

lemma pair_add (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m ≤ i+j)
    (hx : ord i x) (hz : ord i z) (hy : ord j y) :
    P.pair m (x+z) y = P.pair m x y * P.pair m z y := by
  have h : ord (i+1) (P.log (P.up x * P.up z) - P.log (P.up (x+z))) := by
    rw [P.log_mul,P.log_up,P.log_up,P.log_up]
    exact (law_ord hx hz).mono (by omega)
  have e := P.same_left hj hm h (P.order_up hy)
  have c := Subgroup.mem_center_iff.mp (P.pair_center hi hj hm hz hy)
  rw [map_mul, commutatorElement_mul_left_eq_conj_mul] at e
  change P.π m (P.up x) * P.pair m z y * (P.π m (P.up x))⁻¹ * P.pair m x y = _ at e
  rw [c, mul_inv_cancel_right, ← c] at e
  exact e.symm

abbrev Center (m : ℕ) := Additive (Subgroup.center (P.Quot m))

def value (m : ℕ) (x y : D.Slice a N ha) : P.Center m := by
  classical
  exact if h : P.pair m x y ∈ Subgroup.center (P.Quot m) then
    Additive.ofMul ⟨_, h⟩ else 0

def read {m : ℕ} (z : P.Center m) : P.Quot m := z.toMul.val

lemma read_inj : Function.Injective (P.read (m:=m)) := by
  intro x y e
  exact Additive.toMul.injective (Subtype.ext e)

lemma read_add (u v : P.Center m) : P.read (u+v) = P.read u * P.read v := rfl
lemma read_neg (u : P.Center m) : P.read (-u) = (P.read u)⁻¹ := rfl
lemma read_zero (m : ℕ) : P.read (0 : P.Center m) = 1 := rfl

lemma read_value (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m ≤ i+j) (hx : ord i x) (hy : ord j y) :
    P.read (P.value m x y) = P.pair m x y := by
  rw [value, dite_eq_left (P.pair_center hi hj hm hx hy)]
  rfl

lemma value_add (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m ≤ i+j)
    (hx : ord i x) (hz : ord i z) (hy : ord j y) :
    P.value m (x+z) y = P.value m x y + P.value m z y := by
  apply P.read_inj
  rw [P.read_add, P.read_value hi hj hm (hx.add hz) hy, P.read_value hi hj hm hx hy,
    P.read_value hi hj hm hz hy,P.pair_add hi hj hm hx hz hy]

lemma value_skew (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m ≤ i+j) (hx : ord i x) (hy : ord j y) :
    P.value m x y = -P.value m y x := by
  apply P.read_inj
  rw [P.read_neg, P.read_value hi hj hm hx hy,
    P.read_value hj hi (by omega : m ≤ j+i) hy hx, P.pair_skew]

lemma add_value (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m ≤ i+j)
    (hx : ord i x) (hy : ord j y) (hz : ord j z) :
    P.value m x (y+z) = P.value m x y + P.value m x z := by
  rw [P.value_skew hi hj hm hx (hy.add hz), P.value_add hj hi (by omega : m ≤ j+i) hy hz hx,
    P.value_skew hi hj hm hx hy, P.value_skew hi hj hm hx hz, neg_add]

end HaefligerThurston.Hopf.Positive
