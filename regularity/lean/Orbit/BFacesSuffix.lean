import Orbit.BCupDefs

/-! Suffix words of an inhomogeneous face. Only the terminal deletion
requires restoring a right factor to align all the suffixes. -/
noncomputable section
namespace HTOrbit.B

variable {G : Type} [Group G] {m : ℕ}

private theorem start_suffix (b : Fin m → G) {a : ℕ} (ha : a < m) :
    suffix b a = b ⟨a,ha⟩ * suffix b (a+1) := by
  rw [suffix, dite_eq_left ha]

private theorem end_suffix (b : Fin m → G) : suffix b m = 1 := by
  rw [suffix, dite_eq_right (Nat.lt_irrefl m)]

def faceTail (b : Fin (m+1) → G) (j : Fin (m+2)) : G :=
  if j = Fin.last (m+1) then b (Fin.last m) else 1

theorem suffix_face (b : Fin (m+1) → G) (j : Fin (m+2)) (a : ℕ) (ha : a ≤ m) :
    suffix (M.face j b) a * faceTail b j =
      if j.val ≤ a then suffix b (a+1) else suffix b a := by
  by_cases he : a = m
  · subst a
    rw [end_suffix, one_mul, faceTail]
    by_cases hj : j.val ≤ m
    · have hlast : j ≠ Fin.last (m+1) := by
        intro eq
        rw [eq, Fin.val_last] at hj
        omega
      rw [ite_eq_right hlast, ite_eq_left hj, end_suffix]
    · have hlast : j = Fin.last (m+1) := Fin.ext (by rw [Fin.val_last]; omega)
      rw [ite_eq_left hlast, ite_eq_right hj, start_suffix b (Nat.lt_succ_self _),
        end_suffix, mul_one]
      rfl
  have h : a < m := by omega
  rw [start_suffix (M.face j b) h, mul_assoc, suffix_face b j (a+1) h, M.face]
  by_cases hj : j.val ≤ a
  · have hj' : j.val ≤ a+1 := by omega
    simp only [hj, hj', ↓reduceIte]
    exact (start_suffix b (show a+1 < m+1 by omega)).symm
  by_cases hs : j.val = a+1
  · have hj' : j.val ≤ a+1 := hs.le
    simp only [hj, ite_eq_left hs, hj', ↓reduceIte]
    rw [mul_assoc, start_suffix b (show a < m+1 by omega),
      start_suffix b (show a+1 < m+1 by omega)]
    rfl
  · have hj' : ¬j.val ≤ a+1 := by omega
    simp only [hj, hs, hj', ↓reduceIte]
    exact (start_suffix b (show a < m+1 by omega)).symm
termination_by m-a
decreasing_by omega

end HTOrbit.B
