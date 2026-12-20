import Range.ACollarResidue

/-! A difference of collar tags at the same residue either separates exact
endpoints now, or persists with a fixed signed gap at the next digit. -/
noncomputable section
namespace HTRange.A

variable {d B L J m l j x y : ℕ}

namespace Collar

lemma ramp_next (hB : 4 ≤ B) (h : 4*B*x < B^j) : 3/4 ≤ ramp B (j+1) x := by
  have hb : (4:ℝ) ≤ B := by exact_mod_cast hB
  have hp : (0:ℝ) < B := by linarith
  have hs : 4 * (B : ℝ) * x < (B : ℝ)^j := by exact_mod_cast h
  have ht : 4 * (B : ℝ)^j ≤ (B : ℝ)^(j+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le _)
  have he : 4 * (B : ℝ) * x / (B : ℝ)^(j+1) ≤ 1/4 := by
    rw [div_le_iff₀ (pow_pos hp _)]
    linarith
  exact le_trans (by linarith only [he] : (3:ℝ)/4 ≤ 1 - 4 * B * x / (B : ℝ)^(j+1))
    (le_max_right _ _)

lemma read_active [NeZero d] (P : Path d B L J) (hB : 4 ≤ B) (hx : x ≤ B^m)
    (hj : j < m) (ht : tag B m j x ≠ 0) :
    (read P m j x).1 0 ≤ 0 ∧ (read P m (j+1) x).1 0 ≤ -3 := by
  have hB' : 2 ≤ B := by omega
  have hp : B^j ≤ B^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases active ht with h | h
  · have h0 := raw_lower P hB' h
    have h1 := raw_lower P hB' (h.trans_le hp)
    simp only [read, h0, h1, Fin.val_zero, ↓reduceIte]
    change 0 - _ ≤ (0 : ℝ) ∧ 0 - _ ≤ (-3 : ℝ)
    constructor
    · linarith only [ramp_nonneg B j x, ramp_nonneg B j (B^m-x)]
    · linarith only [ramp_next hB h, ramp_nonneg B (j+1) (B^m-x)]
  · have h0 := raw_upper P hB' hx hj.le h
    have h1 := raw_upper P hB' hx hj (h.trans_le hp)
    simp only [read, h0, h1, Fin.val_zero, ↓reduceIte]
    change 0 - _ ≤ (0 : ℝ) ∧ 0 - _ ≤ (-3 : ℝ)
    constructor
    · linarith only [ramp_nonneg B j x, ramp_nonneg B j (B^m-x)]
    · linarith only [ramp_next hB h, ramp_nonneg B (j+1) x]

lemma read_inactive (P : Path d B L J) (hB : 2 ≤ B) (i : Fin d)
    (h : B^j ≤ 4*B*x ∧ B^j ≤ 4*B*(B^m-x)) : 0 ≤ (read P m j x).1 i := by
  simpa [read, ramp_off hB h.1, ramp_off hB h.2] using ((raw_bounds P j x).1 i).1

lemma active_gap [NeZero d] (P : Path d B L J) (hB : 4 ≤ B)
    (hx : x ≤ B^m) (hy : y ≤ B^l) (hj : j < m) (hj' : j < l)
    (hr : x % B^j = y % B^j) (ht : tag B m j x ≠ 0) (ht' : tag B l j y = 0) :
    (read P m j x).1 0 - (read P l j y).1 0 ≤ 0 ∧
    (read P m (j+1) x).1 0 - (read P l (j+1) y).1 0 ≤ -3 := by
  have hB' : 2 ≤ B := by omega
  obtain ⟨h₀,h₁⟩ := read_active P hB hx hj ht
  have hy₀ := read_inactive P hB' 0 (inactive ht')
  have hn := inactive_next hB' hx hy hj.le hj'.le hr ht ht'
  have hy₁ := read_inactive P hB' 0 hn
  exact ⟨(sub_le_self _ hy₀).trans h₀, (sub_le_self _ hy₁).trans h₁⟩

lemma opposite_gap [NeZero d] (P : Path d B L J) (hB : 2 ≤ B)
    (hx : x ≤ B^m) (hy : y ≤ B^l) (hj : j ≤ m) (hj' : j ≤ l)
    (hr : x % B^j = y % B^j) (ht : tag B m j x ≠ tag B l j y)
    (ha : tag B m j x ≠ 0) (ha' : tag B l j y ≠ 0) :
    4 ≤ |(read P m j x).1 0 - (read P l j y).1 0| := by
  rcases active ha with h₁ | h₁ <;> rcases active ha' with h₂ | h₂
  · exact (ht (by simp [tag, h₁, h₂])).elim
  · obtain ⟨rfl,rfl⟩ := opposite hy hj' hr (shrink hB h₁) (shrink hB h₂)
    rw [read_start P hB hj, read_finish P hB hj']
    norm_num
  · obtain ⟨rfl,rfl⟩ := opposite hx hj hr.symm (shrink hB h₂) (shrink hB h₁)
    rw [read_start P hB hj', read_finish P hB hj]
    norm_num
  · have hn : ¬ 4*B*x < B^j := fun h => (not_lt.mpr (exclusive hB hj h)) h₁
    have hn' : ¬ 4*B*y < B^j := fun h => (not_lt.mpr (exclusive hB hj' h)) h₂
    exact (ht (by simp [tag, hn, hn', h₁, h₂])).elim

end Collar

lemma read_tag_sep [NeZero d] (P : Path d B L J) (hB : 4 ≤ B)
    (hx : x ≤ B^m) (hy : y ≤ B^l) (hj : j < m) (hj' : j < l)
    (hr : x % B^j = y % B^j) (ht : tag B m j x ≠ tag B l j y) :
    4 ≤ |(read P m j x).1 0 - (read P l j y).1 0| ∨
    (0 ≤ (read P m j x).1 0 - (read P l j y).1 0 ∧
      3 ≤ (read P m (j+1) x).1 0 - (read P l (j+1) y).1 0) ∨
    ((read P m j x).1 0 - (read P l j y).1 0 ≤ 0 ∧
      (read P m (j+1) x).1 0 - (read P l (j+1) y).1 0 ≤ -3) := by
  by_cases ha : tag B m j x = 0
  · have ha' : tag B l j y ≠ 0 := fun h => ht (ha.trans h.symm)
    obtain ⟨h₀,h₁⟩ := Collar.active_gap P hB hy hx hj' hj hr.symm ha' ha
    exact Or.inr (Or.inl ⟨by linarith only [h₀], by linarith only [h₁]⟩)
  by_cases ha' : tag B l j y = 0
  · exact Or.inr (Or.inr (Collar.active_gap P hB hx hy hj hj' hr ha ha'))
  exact Or.inl (Collar.opposite_gap P (by omega) hx hy hj.le hj'.le hr ht ha ha')

end HTRange.A
