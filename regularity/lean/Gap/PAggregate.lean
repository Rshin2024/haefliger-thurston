import Gap.PLayer
import Gap.PMix
import Gap.PBudget
import Gap.PInterface

/-! Average the determinant-normalized integer representatives. The far
remainder is paid once per word, independently of the number of levels. -/
namespace Gap.P
open Finset
variable {I : Type} [Fintype I] {p j : ℕ} {M : I → Mat ℤ} {X N : ℝ}

theorem normalize_det {u : ℕ} {Z : Mat ℤ}
    (hp : 1 ≤ p) (hz : Z.det = (p:ℤ)^(2*u)) :
    (Z.normalize ((p:ℝ)^u)).det = 1 := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have h : (Z.a:ℝ)*Z.d - (Z.b:ℝ)*Z.c = (p:ℝ)^(2*u) := by
    unfold Mat.det at hz
    exact_mod_cast hz
  simp only [Mat.det,Mat.normalize]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, h, ← sq, ← pow_mul,
      Nat.mul_comm 2 u]
  exact div_self (by positivity)

private theorem weight_nonneg (W : WordData p j M X) (N : ℝ)
    (l : Fin (2*j) → I) (u : ℕ) : 0 ≤ weight W N u l := by
  unfold weight
  apply sum_nonneg
  intro Z _
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem trace_upper (W : WordData p j M X) (hp : 1 ≤ p) (hx : 2 ≤ X)
    (htr : TrcBounds X) (hN : X^400 ≤ N) (hN' : N ≤ X^401)
    (l : Fin (2*j) → I) :
    trc N ((word M (2*j) true l).normalize ((p:ℝ)^j)) ≤
      (∑ u ∈ range (j+1), weight W N u l) + 1 / X^24 := by
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) hx
  rw [W.norm_eq]
  apply le_trans (le_abs_self _)
  by_cases h : |((W.Z l).normalize ((p:ℝ)^(W.v l))).delta| < 1 / X^240
  · have hm : W.Z l ∈ labels W (W.v l) :=
      mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, rfl, h⟩, rfl⟩
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (single_le_sum (f := fun u => weight W N u l)
      (fun u _ => weight_nonneg W N l u)
      (mem_range.mpr (Nat.lt_succ_of_le (W.vle l))))
    unfold weight
    refine le_trans ?_ (single_le_sum (a := W.Z l) ?_ hm)
    · simp
    · intro Z _
      split
      · exact abs_nonneg _
      · exact le_rfl
  · have far := (htr N hN hN' _ (normalize_det hp (W.det l)) (W.bound l)).2.2
    exact (far (not_lt.mp h)).trans (le_add_of_nonneg_left
      (sum_nonneg (fun u _ => weight_nonneg W N l u)))

/-- The scalar combination only needs the indicated denominator decomposition
and the pointwise and fixed-denominator bounds. -/
theorem power_bound [Nonempty I] (W : WordData p j M X) (hp : 1 ≤ p) (hx : 2 ≤ X)
    (htr : TrcBounds X) (count : NearSum X)
    (hN : X^400 ≤ N) (hN' : N ≤ X^401)
    (hq : X^800 ≤ (p:ℝ)^j) (hQ : (p:ℝ)^j ≤ X^801) (h4 : (4:ℝ)^j ≤ X) :
    powerTrace p j M N ≤ 1 / X^16 := by
  have single : R.Scalar X N := by
    intro A ha hb
    have h := htr N hN hN' A ha hb
    exact ⟨h.1,h.2.1⟩
  exact (mix_avg (j:=j) _ (weight W N) (trace_upper W hp hx htr hN hN')
    (weight_bound W hp hx hq hQ count single)).trans (trace_budget hx h4)

end Gap.P
