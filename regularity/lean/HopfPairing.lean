import HopfJacobi

/-!
# Extend the weight pairing to all inputs

Summing the homogeneous pairs of total weight m gives a biadditive
alternating function on the full Lie algebra. Its value on Lie triples
vanishes by Hall–Witt.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Positive
open WeightedCE WeightedCE.Grading Band Local Local.Integral
open scoped commutatorElement IsMulCommutative

variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [Group H]
  {D : Grading L} {a N : ℤ} {ha : 0 ≤ a} {ts : Terms}
  (P : Positive ts D N ha H)
  {i j k m : ℕ} {x y z : D.Slice a N ha} {u v w : Extension H}


def raw (m : ℕ) (x y : D.Slice a N ha) : P.Center m :=
  ∑ i ∈ Finset.range (m+1), if 1 ≤ i ∧ i < m then
    P.value m (component i x) (component (m-i) y) else 0

lemma raw_add (x y z : D.Slice a N ha) :
    P.raw m (x+y) z = P.raw m x z + P.raw m y z := by
  unfold raw
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [map_add]
    exact P.value_add hi.1 (by omega) (by omega)
      (hom_component x i).ord (hom_component y i).ord (hom_component z (m-i)).ord
  · rw [add_zero]

lemma add_raw (x y z : D.Slice a N ha) :
    P.raw m x (y+z) = P.raw m x y + P.raw m x z := by
  unfold raw
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [map_add]
    exact P.add_value hi.1 (by omega) (by omega)
      (hom_component x i).ord (hom_component y (m-i)).ord (hom_component z (m-i)).ord
  · rw [add_zero]

@[simp] lemma raw_zero (y : D.Slice a N ha) (m : ℕ) : P.raw m 0 y = 0 := by
  simp [raw,value_zero]

@[simp] lemma zero_raw (x : D.Slice a N ha) (m : ℕ) : P.raw m x 0 = 0 := by
  simp [raw,zero_value]

lemma raw_hom (hi : 1 ≤ i) (hj : 1 ≤ j) (hx : hom i x) (hy : hom j y) (m : ℕ) :
    P.raw m x y = if i+j = m then P.value m x y else 0 := by
  rw [raw,Finset.sum_eq_single i]
  · rw [hx.same, component_hom hy]
    by_cases e : i+j=m
    · rw [ite_eq_left e,ite_eq_left (by omega : m-i=j),
        ite_eq_left (by omega : 1 ≤ i ∧ i<m)]
    · rw [ite_eq_right e]
      by_cases h : 1 ≤ i ∧ i<m
      · rw [ite_eq_left h,ite_eq_right (by omega : m-i ≠ j),P.zero_value]
      · rw [ite_eq_right h]
  · intro r _ hr
    rw [component_hom hx,ite_eq_right hr]
    simp [value_zero]
  · intro h
    rw [Finset.mem_range] at h
    exact ite_eq_right (by omega)

lemma raw_skew (x y : D.Slice a N ha) (m : ℕ) : P.raw m x y = -P.raw m y x := by
  induction x using hom_induction P.pos with
  | zero => simp
  | add p q hp hq => rw [P.raw_add,P.add_raw,hp,hq,neg_add]
  | single i hi x hx =>
    induction y using hom_induction P.pos with
    | zero => simp
    | add p q hp hq => rw [P.add_raw,P.raw_add,hp,hq,neg_add]
    | single j hj y hy =>
      rw [P.raw_hom hi hj hx hy,P.raw_hom hj hi hy hx,add_comm j i]
      split
      · rename_i h
        exact P.value_skew hi hj h.ge hx.ord hy.ord
      · rw [neg_zero]

lemma raw_cyclic (x y z : D.Slice a N ha) (m : ℕ) :
    P.raw m ⁅x,y⁆ z + P.raw m ⁅z,x⁆ y + P.raw m ⁅y,z⁆ x = 0 := by
  induction x using hom_induction P.pos with
  | zero => simp
  | add p q hp hq =>
    rw [add_lie,lie_add,P.raw_add,P.raw_add,P.add_raw]
    refine Eq.trans ?_ ((congrArg₂ (·+·) hp hq).trans (zero_add _))
    abel
  | single i hi x hx =>
    induction y using hom_induction P.pos with
    | zero => simp
    | add p q hp hq =>
      rw [lie_add,add_lie,P.raw_add,P.add_raw,P.raw_add]
      refine Eq.trans ?_ ((congrArg₂ (·+·) hp hq).trans (zero_add _))
      abel
    | single j hj y hy =>
      induction z using hom_induction P.pos with
      | zero => simp
      | add p q hp hq =>
        rw [add_lie,lie_add,P.add_raw,P.raw_add,P.raw_add]
        refine Eq.trans ?_ ((congrArg₂ (·+·) hp hq).trans (zero_add _))
        abel
      | single k hk z hz =>
        rw [P.raw_hom (by omega) hk (hx.br hy) hz, P.raw_hom (by omega) hj (hz.br hx) hy,
          P.raw_hom (by omega) hi (hy.br hz) hx,show k+i+j=i+j+k by omega,
          show j+k+i=i+j+k by omega]
        split
        · rename_i e
          exact P.cyclic hi hj hk e.ge hx.ord hy.ord hz.ord
        · simp

end HaefligerThurston.Hopf.Positive
