import Gap.FData
import Gap.FStepBase
import Gap.FLine

/-! Unique predecessor for a fixed letter and unique possible letter
after removal of the common prime power. -/
namespace Gap.F

variable {I : Type} [Fintype I] {p b : ℕ} {M : I → Mat ℤ} {δ : ℝ}

theorem step_letter_det (h : Letters p M δ) (s : Bool) (i : I) :
    (letter M s i).det = (p : ℤ) := by
  cases s <;> simp [letter, h.det]

theorem one_prev (h : Letters p M δ) (s : Bool) (i : I) {Y Z : Mat ℤ}
    (he : letter M s i * Y = letter M s i * Z) : Y = Z := by
  apply step_cancel_det _ he
  rw [step_letter_det h]
  exact_mod_cast h.prime.ne_zero

theorem step_letter_equal (h : Letters p M δ) (hd : δ ≤ 1 / 10) (s : Bool)
    {i j : I} (hm : Div (p : ℤ) ((letter M s i).adj * letter M s j)) :
    i = j := by
  have hn : (((letter M s i).adj * letter M s j).normalize p).Near δ := by
    cases s
    · exact h.left i j
    · simpa [letter] using h.right i j
  obtain ⟨T,hT⟩ := hm
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast h.prime.ne_zero
  have hT1 : T = 1 := by
    apply step_near_scale hp hd
    rw [← hT]
    simpa only [Int.cast_natCast] using hn
  have he : letter M s i = letter M s j := by
    apply step_cancel_det (A := (letter M s i).adj)
    · rwa [Mat.det_adj, step_letter_det h]
    · rw [Mat.adj_mul, step_letter_det h, hT, hT1]
  apply h.inj
  cases s
  · exact he
  · simpa [letter] using congrArg Mat.adj he

theorem one_index (h : Letters p M δ) (hd : δ ≤ 1 / 10) (s : Bool)
    {i j : I} {X Y Z : Mat ℤ} (hn : ¬ Div ((p : ℤ)^(b+1)) X)
    (hy : Div ((p : ℤ)^b) Y) (hz : Div ((p : ℤ)^b) Z)
    (ei : letter M s i * Y = X) (ej : letter M s j * Z = X) : i = j := by
  obtain ⟨U, rfl⟩ := hy
  obtain ⟨V, rfl⟩ := hz
  rw [Mat.mul_scale] at ei ej
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast h.prime.ne_zero
  have he : letter M s i * U = letter M s j * V :=
    step_scale_injective (pow_ne_zero b hp) (ei.trans ej.symm)
  apply step_letter_equal h hd s
  apply same_line h.prime (step_letter_det h s i) (step_letter_det h s j) he
  rintro ⟨T,hT⟩
  apply hn
  refine ⟨T, ?_⟩
  rw [← ei, hT, Mat.scale_scale, pow_succ]

end Gap.F
