import Gap.MBase
import Mathlib.Tactic.Linarith

/-! Finite boxes giving simultaneous bounds on both relative matrix products. -/
noncomputable section
namespace Gap.F

private theorem bins {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : ℝ → Fin m,
      ∀ x y : ℝ, |x| ≤ 64 → |y| ≤ 64 → f x = f y → |x-y| ≤ ε := by
  let n := ⌊(128 : ℝ) / ε⌋₊
  let i (x : ℝ) := ⌊(x + 64) / ε⌋₊
  let f (x : ℝ) : Fin (n+1) := ⟨min (i x) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have readBin (x : ℝ) (hx : |x| ≤ 64) : (f x).val = i x := by
    apply min_eq_left
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) he.le)
  have close (x y : ℝ) (hy : |y| ≤ 64) (h : i x = i y) : x - y ≤ ε := by
    have lo : (i y : ℝ) ≤ (y + 64) / ε :=
      Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hy).1]) he.le)
    have hi : (x + 64) / ε < (i x : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [h] at hi
    have h' : (x + 64) / ε - (y + 64) / ε ≤ 1 := by linarith
    rw [← sub_div, div_le_iff₀ he, one_mul] at h'
    linarith
  refine ⟨n+1, Nat.succ_pos _, f, ?_⟩
  intro x y hx hy hxy
  have h := congrArg Fin.val hxy
  rw [readBin x hx, readBin y hy] at h
  exact abs_sub_le_iff.mpr ⟨close x y hy h, close y x hx h.symm⟩

private def diff (B C : Mat ℝ) : Mat ℝ :=
  ⟨B.a - C.a, B.b - C.b, B.c - C.c, B.d - C.d⟩

private theorem adj_bound {A : Mat ℝ} {L : ℝ} (h : A.Bound L) : A.adj.Bound L := by
  simp only [Mat.Bound, Mat.adj_a, Mat.adj_b, Mat.adj_c, Mat.adj_d, abs_neg]
  exact ⟨h.2.2.2, h.2.1, h.2.2.1, h.1⟩

private theorem adj_diff (A B : Mat ℝ) : diff A.adj B.adj = (diff A B).adj := by
  ext <;> simp [diff] <;> ring

private theorem mul_diff (A B C : Mat ℝ) : diff (A*B) (A*C) = A * diff B C := by
  ext <;> simp only [diff, Mat.mul_a, Mat.mul_b, Mat.mul_c, Mat.mul_d] <;> ring

private theorem mul_near {δ : ℝ} {A B C : Mat ℝ}
    (hA : A.Bound 64) (hBC : (diff B C).Bound (δ / 128)) (hC : A * C = 1) :
    (A * B).Near δ := by
  have entry {a b x y : ℝ} (ha : |a| ≤ 64) (hb : |b| ≤ 64)
      (hx : |x| ≤ δ / 128) (hy : |y| ≤ δ / 128) : |a*x + b*y| ≤ δ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have hax := mul_le_mul ha hx (abs_nonneg _) (by norm_num)
    have hby := mul_le_mul hb hy (abs_nonneg _) (by norm_num)
    linarith
  have h : (A * diff B C).Bound δ :=
    ⟨entry hA.1 hA.2.1 hBC.1 hBC.2.2.1,
      entry hA.1 hA.2.1 hBC.2.1 hBC.2.2.2,
      entry hA.2.2.1 hA.2.2.2 hBC.1 hBC.2.2.1,
      entry hA.2.2.1 hA.2.2.2 hBC.2.1 hBC.2.2.2⟩
  rw [← mul_diff, hC] at h
  simpa only [Mat.Near, Mat.Bound, diff, Mat.one_a, Mat.one_b, Mat.one_c, Mat.one_d,
    sub_zero] using h

/-- One color bounds the left and right quotients of determinant-one matrices. -/
theorem boxes {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ∃ color : Mat ℝ → Fin m, ∀ A B,
      Mat.Bound A 64 → Mat.Bound B 64 → A.det = 1 → B.det = 1 →
      color A = color B → (A.adj * B).Near δ ∧ (A * B.adj).Near δ := by
  obtain ⟨k, hk, f, hf⟩ := bins (div_pos hd (by norm_num : (0 : ℝ) < 128))
  let : NeZero k := ⟨hk.ne'⟩
  let J := Fin k × Fin k × Fin k × Fin k
  let code (A : Mat ℝ) : J := (f A.a, f A.b, f A.c, f A.d)
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, Fintype.card_pos, e ∘ code, ?_⟩
  intro A B hA hB ha _ hc
  have he : (f A.a, f A.b, f A.c, f A.d) = (f B.a, f B.b, f B.c, f B.d) :=
    e.injective hc
  simp only [Prod.mk.injEq] at he
  have hdiff : (diff B A).Bound (δ / 128) :=
    ⟨hf B.a A.a hB.1 hA.1 he.1.symm,
      hf B.b A.b hB.2.1 hA.2.1 he.2.1.symm,
      hf B.c A.c hB.2.2.1 hA.2.2.1 he.2.2.1.symm,
      hf B.d A.d hB.2.2.2 hA.2.2.2 he.2.2.2.symm⟩
  refine ⟨mul_near (adj_bound hA) hdiff (Mat.adj_mul_of_det ha),
    mul_near hA ?_ (Mat.mul_adj_of_det ha)⟩
  rw [adj_diff]
  exact adj_bound hdiff

end Gap.F
