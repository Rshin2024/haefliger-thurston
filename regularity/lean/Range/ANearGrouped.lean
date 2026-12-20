import Range.ANearBase

/-! Three levels of lookahead recover both truncated endpoint distances.
A distance below the clipping threshold activates the next collar test,
whose residue then determines the entire distance. -/
namespace HTRange.A

variable {p B : ℕ} {a b : Addr p}

private lemma lower_tag {m t x : ℕ} :
    tag B m t x = 1 ↔ 4 * B * x < B^t := by
  unfold tag
  split_ifs <;> simp_all

private lemma upper_tag {m t x : ℕ} (hB : 4 ≤ B) (ht : t ≤ m) (hx : x ≤ B^m) :
    tag B m t x = 2 ↔ 4 * B * (B^m - x) < B^t := by
  have ht' : B^t ≤ B^m := Nat.pow_le_pow_right (by omega) ht
  have he : 2 * B^m ≤ 4 * B * x + 4 * B * (B^m - x) := by
    rw [← Nat.mul_add,Nat.add_sub_of_le hx]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold tag
  split_ifs <;> omega

private lemma recover_clip {j x y : ℕ} (hB : 4 ≤ B)
    (h : 4*B*x < B^(j+2) ↔ 4*B*y < B^(j+2))
    (hr : x % B^(j+2) = y % B^(j+2)) : min x (B^j) = min y (B^j) := by
  have pos : 0 < 4*B := by omega
  have small (z : ℕ) (hz : z < B^j) : 4*B*z < B^(j+2) := by
    apply (Nat.mul_lt_mul_of_pos_left hz pos).trans_le
    rw [pow_add,mul_comm (B^j),pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B hB)
  by_cases hx : 4*B*x < B^(j+2)
  · have hy := h.mp hx
    rw [Nat.mod_eq_of_lt ((Nat.le_mul_of_pos_left x pos).trans_lt hx),
      Nat.mod_eq_of_lt ((Nat.le_mul_of_pos_left y pos).trans_lt hy)] at hr
    rw [hr]
  have mx : B^j ≤ x := le_of_not_gt (fun h' => hx (small x h'))
  have my : B^j ≤ y := le_of_not_gt (fun h' => hx (h.mpr (small y h')))
  rw [min_eq_right mx,min_eq_right my]

theorem near_of_grouped (hB : 4 ≤ B) {a b : Addr p} (ha : Legal B a) (hb : Legal B b)
    {k j : ℕ} (hj : j+3 ≤ k) (hg : Grouped B k a b) : Near B j a b := by
  rcases hg with he | ⟨hka,hkb,hr,ht⟩
  · exact .inl he
  have hja : j+2 ≤ a.1 := by omega
  have hjb : j+2 ≤ b.1 := by omega
  have hs (i : Fin p) : tag B a.1 (j+2) (a.2 i) = tag B b.1 (j+2) (b.2 i) :=
    congrFun (ht (j+2) (by omega)) i
  have hres : Res B (j+2) a b := hr.mono (by omega)
  refine .inr ⟨by omega,by omega,hr.mono (by omega),?_,?_⟩
  · intro i
    refine recover_clip hB ?_ (hres i)
    rw [← lower_tag (m := a.1), ← lower_tag (m := b.1) (x := b.2 i), hs i]
  · intro i
    refine recover_clip hB ?_ ?_
    · rw [← upper_tag hB hja (ha i), ← upper_tag hB hjb (hb i), hs i]
    have hp : B^a.1 ≡ B^b.1 [MOD B^(j+2)] :=
      (pow_dvd_pow B hja).modEq_zero_nat.trans (pow_dvd_pow B hjb).zero_modEq_nat
    exact Nat.ModEq.sub (ha i) (hb i) hp (hres i)

end HTRange.A
