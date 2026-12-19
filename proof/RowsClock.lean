import RowsSchedule

/-! The number of stages indexed by a row is allowed to grow without
bound. The row number and the width have logarithms at most linear in
the stage number. -/
namespace HaefligerThurston.Rows
open HaefligerThurston.Hopf.Rewrite

variable (B : Book) (m : ℕ)

lemma time_input (B : Book) (m : ℕ) : m ≤ duration B m := by
  unfold duration
  have h : 0 < budget B.rules (width B m) := by unfold budget;omega
  exact (show m ≤ 1+m+1+mixedLength B m by omega).trans (Nat.le_mul_of_pos_right _ h)

lemma length_row (i : ℕ) : length B m i ≤ (m+width B 1+1)*(first B m i+1) := by
  cases i with
  | zero =>
    rw [length]
    exact (show m ≤ m+width B 1+1 by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  | succ i =>
    have t : length B m i ≤ time B m i := time_input ..
    apply (output_le _ _).trans
    apply (width_linear _ _).trans
    rw [first]
    exact Nat.mul_le_mul (by omega) (by omega)

def rowsBound : ℕ := (width B 1+1)*(m+width B 1+2)
lemma span_row (r : ℕ) : span B m (level B m r) ≤ rowsBound B m * (r+1) := by
  have a := lower B m r
  have b := length_row B m (level B m r)
  unfold span
  apply (width_linear _ _).trans
  rw [rowsBound, Nat.mul_assoc]
  apply Nat.mul_le_mul (Nat.le_succ _)
  have c : length B m (level B m r) ≤ (m+width B 1+1)*(r+1) :=
    b.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ a))
  rw [show m+width B 1+2 = m+width B 1+1+1 by rfl,Nat.succ_mul]
  omega

def mass (i : ℕ) := 1 + first B m i + (length B m i+1)^2
def ratio := 1 + duration B 1 + (width B 1 + 1)^2 + 2*width B 1

lemma mass_pos (i : ℕ) : 0 < mass B m i := by unfold mass;omega
lemma ratio_pos : 0 < ratio B := by unfold ratio;omega

lemma time_mass (i : ℕ) : time B m i ≤ duration B 1 * mass B m i :=
  (duration_quadratic B _).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

lemma linear_mass (i : ℕ) : length B m i+1 ≤ mass B m i := by
  apply (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
  exact Nat.le_add_left _ _

lemma width_mass (i : ℕ) : span B m i ≤ width B 1 * mass B m i :=
  (width_linear _ _).trans (Nat.mul_le_mul_left _ (linear_mass _ _ _))

lemma mass_step (i : ℕ) : mass B m (i+1) ≤ ratio B * mass B m i := by
  have a : length B m (i+1) + 1 ≤ (width B 1+1) * (length B m i+1) := by
    rw [Nat.succ_mul,length]
    have h := (output_le _ _).trans (width_linear B (length B m i))
    omega
  have b : (length B m (i+1) + 1)^2 ≤ (width B 1+1)^2 * mass B m i := by
    apply (Nat.pow_le_pow_left a 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have c := time_mass B m i
  have e : 1 + first B m i ≤ mass B m i := Nat.le_add_right _ _
  rw [mass,first,ratio,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul]
  omega

lemma mass_estimate (i : ℕ) : mass B m i ≤ mass B m 0 * ratio B ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',←mul_assoc,mul_comm (mass B m 0),mul_assoc]
    exact (mass_step B m i).trans (Nat.mul_le_mul_left _ ih)

lemma address_mass (r : ℕ) :
    r + 2 * span B m (level B m r) + 1 ≤ mass B m 0 * ratio B ^ (level B m r+1) := by
  let i := level B m r
  have a := upper B m r
  rw [first] at a
  have b := time_mass B m i
  have c := Nat.mul_le_mul_left 2 (width_mass B m i)
  rw [←Nat.mul_assoc] at c
  have e : 1 + first B m i ≤ mass B m i := Nat.le_add_right _ _
  rw [pow_succ',←mul_assoc,mul_comm (mass B m 0),mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left (ratio B) (mass_estimate B m i))
  rw [ratio,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul]
  change r < first B m i + time B m i at a
  change r + 2*span B m i + 1 ≤ _
  omega

end HaefligerThurston.Rows
