import AnyRates

/-! The high-order collar bound has the same Sobolev index as the
input word. The power increase is independent of that index. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff


def power (b : Budget) := b.P + 96*8

variable {μ : Measure (HaefligerThurston.DimSpace dim)} {J : ℕ} {P : Collar.Sobolev.Result μ J}
    {b : Budget} {K n i : ℕ} {x : ℝ} {F : ℕ → ℝ} {l : Word (HaefligerThurston.DimGroup dim)} {g : (HaefligerThurston.DimGroup dim)}
    (R : Rates μ K b F)

namespace Rates
lemma piece_bound (v : Price i x (height μ n l)) (hn : depth P ≤ n)
    (old : wordBound μ (errWidth K b) x R.previous)
    (hx : x ≤ P.cut (n-P.s))
    (h : Piece P K b i x (envelope F μ i l) g) :
    sob μ n g ≤ bill i x (power b) (height μ n l) (R.factor P n) := by
  rcases h with rfl|⟨a,t,_,_,e⟩
  · rw [sob_one]
    exact zero_le_one.trans (v.ge (R.factor_ge _ _) _)
  have y := e (n-P.s) hx
  have q : P.s ≤ n := (show P.s ≤ depth P by unfold depth;omega).trans hn
  rw [Nat.add_sub_of_le q] at y
  have u := R.error_bound v hn old t
  have p := v.plus (R.error_ge _) u
  have m := v.prod (one_le_mul_of_one_le_of_one_le (by norm_num) (R.error_ge n))
    (feeWidth_ge P (n-P.s)) (costWidth_pos P (n-P.s) i).le (width_paid P (n-P.s) i) p
  exact y.trans (v.lose (R.factor_ge P n) m 96 8)

lemma union_bound (v : Price i x (height μ n l)) (hn : depth P ≤ n)
    (old : wordBound μ (errWidth K b) x R.previous)
    (hx : x ≤ P.cut (n-P.s))
    (h : Base P b i x (envelope F μ i l) g ∨ Piece P K b i x (envelope F μ i l) g) :
    sob μ n g ≤ bill i x (power b) (height μ n l) (R.combine P n) := by
  rcases h with a|e
  · exact (R.base_bound v hn a).trans
      (v.mono (R.first_ge _) (le_max_left ..) (Nat.le_add_right ..))
  · exact (R.piece_bound v hn old hx e).trans
      (v.mono (R.factor_ge _ _) (le_max_right ..) le_rfl)

lemma high (v : Price i x (height μ n l)) (hn : depth P ≤ n)
    (old : wordBound μ (errWidth K b) x R.previous)
    (new : wordBound μ (K+1+K) x R.merged)
    (hx : x ≤ P.cut (n-P.s))
    (h : Aux P K b i x (envelope F μ i l) g) :
    sob μ n g ≤ bill i x (power b) (height μ n l) (R.last P n) := by
  have k := (depth_core P).trans hn
  apply le_trans _ (v.scale (R.combine_ge P n) (R.mergeGe n) le_rfl)
  refine new _ ?_ _ (Allowed.as_word h) n k _
    (zero_le_one.trans (v.ge (R.combine_ge _ _) _))
    (fun _ e => R.union_bound v hn old hx e)
  rintro u (a|e)
  · exact ⟨Base.inside a,Base.core_le a⟩
  · exact ⟨Delivered.inside e,(Delivered.low e).2.trans
      (pow_le_pow_of_le_one v.pos.le v.cap (by decide))⟩

end Rates
end HaefligerThurston.Dimension
