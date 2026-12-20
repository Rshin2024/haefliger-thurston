import Range.AAddress

/-! Arithmetic of the two end collars and their interaction with the residue test. -/
namespace HTRange.A.Collar
variable {B j m l x y : ℕ}

lemma shrink (hB : 2 ≤ B) (h : 4 * B * x < B^j) : 4 * x < B^j :=
  (Nat.mul_le_mul_right x (show 4 ≤ 4*B by omega)).trans_lt h

lemma upper_res (hx : x ≤ B^m) (hj : j ≤ m) (hu : B^m - x < B^j) :
    x % B^j + (B^m - x) = 0 ∨ x % B^j + (B^m - x) = B^j := by
  have h := Nat.mod_add_mod_eq (a := x) (b := B^m - x) (c := B^j)
  rw [Nat.mod_eq_of_lt hu, Nat.add_sub_of_le hx,
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow B hj)] at h
  split at h <;> omega

lemma low_eq (hr : x % B^j = y % B^j) (hl : 4*x < B^j) (hl' : 4*y < B^j) :
    x = y := by
  rwa [Nat.mod_eq_of_lt (show x < B^j by omega), Nat.mod_eq_of_lt (show y < B^j by omega)] at hr

lemma high_eq (hx : x ≤ B^m) (hy : y ≤ B^l) (hj : j ≤ m) (hj' : j ≤ l)
    (hr : x % B^j = y % B^j) (hu : 4*(B^m - x) < B^j) (hu' : 4*(B^l - y) < B^j) :
    B^m - x = B^l - y := by
  have h := upper_res hx hj (by omega)
  have h' := upper_res hy hj' (by omega)
  omega

lemma opposite (hy : y ≤ B^l) (hj' : j ≤ l) (hr : x % B^j = y % B^j)
    (hl : 4*x < B^j) (hu : 4*(B^l - y) < B^j) : x = 0 ∧ y = B^l := by
  have h := upper_res hy hj' (by omega)
  rw [Nat.mod_eq_of_lt (show x < B^j by omega)] at hr
  omega

lemma exclusive (hB : 2 ≤ B) (hj : j ≤ m) (hl : 4*B*x < B^j) :
    B^j ≤ 4*B*(B^m-x) := by
  have hp : B^j ≤ B^m := Nat.pow_le_pow_right (by omega) hj
  have h := shrink hB hl
  by_contra! h'
  have := shrink hB h'
  omega

lemma inactive (h : tag B m j x = 0) : B^j ≤ 4*B*x ∧ B^j ≤ 4*B*(B^m-x) := by
  unfold tag at h
  split_ifs at h <;> omega

lemma active (h : tag B m j x ≠ 0) :
    4*B*x < B^j ∨ 4*B*(B^m-x) < B^j := by
  unfold tag at h
  split_ifs at h <;> omega

lemma inactive_next (hB : 2 ≤ B) (hx : x ≤ B^m) (hy : y ≤ B^l)
    (hj : j ≤ m) (hj' : j ≤ l) (hr : x % B^j = y % B^j)
    (ht : tag B m j x ≠ 0) (ht' : tag B l j y = 0) :
    B^(j+1) ≤ 4*B*y ∧ B^(j+1) ≤ 4*B*(B^l-y) := by
  obtain ⟨hl',hu'⟩ := inactive ht'
  have hp : 0 < B^j := pow_pos (by omega) _
  have h1 : B^j ≤ 4*y := by
    by_contra! he
    rcases active ht with hl | hu
    · rw [low_eq hr (shrink hB hl) he] at hl
      omega
    · have h := (opposite hx hj hr.symm he (shrink hB hu)).1
      simp [h] at hl'
      omega
  have h2 : B^j ≤ 4*(B^l-y) := by
    by_contra! he
    rcases active ht with hl | hu
    · have h := (opposite hy hj' hr (shrink hB hl) he).2
      simp [h] at hu'
      omega
    · rw [high_eq hx hy hj hj' hr (shrink hB hu) he] at hu
      omega
  rw [pow_succ', Nat.mul_comm 4 B, Nat.mul_assoc, Nat.mul_assoc B 4 (B^l-y)]
  exact ⟨Nat.mul_le_mul_left B h1, Nat.mul_le_mul_left B h2⟩

end HTRange.A.Collar
