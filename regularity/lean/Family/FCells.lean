import Family.FBump
import Family.FCenters
import Family.FData
import Family.WGridInterface

/-! Assembly of the grid and its uniform support and derivative estimates. -/
noncomputable section
namespace HTFamily.F

open Metric
open scoped ContDiff

/-- Choose the geometric constants before the amplitude and grid level. -/
theorem cells_exists {d : ℕ} [NeZero d] (x : E d) (r : ℝ) (hr : 0 < r) :
    ∃ β B : ℝ, 0 < β ∧ 1 ≤ B ∧ ∀ (a : ℝ) (n : ℕ),
      ∃ G : Grid d n, G.amp = a ∧ Cells G x r β B := by
  obtain ⟨β, hβ, centers⟩ := gridCenters x r hr
  obtain ⟨B, hB, bumps⟩ := scaled_bump d β hβ
  refine ⟨β, B, hβ, hB, ?_⟩
  intro a n
  obtain ⟨z, hsep, hsub⟩ := centers n
  have hw : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let b (i : Cell d n) := (bumps (wh n) hw (z i)).choose
  have hb (i : Cell d n) := (bumps (wh n) hw (z i)).choose_spec
  refine ⟨⟨z, b, a⟩, rfl, hsep, hsub, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => (hb i).1
  · exact fun i => (hb i).2.1
  · exact fun i => (hb i).2.2.2.1
  · exact fun i => (hb i).2.2.1
  · exact fun i => (hb i).2.2.2.2

/-- The closed-ball support estimates imply all the analytic grid data. -/
theorem Cells.data {d n : ℕ} [NeZero d] {G : Grid d n} {x : E d} {r β B L : ℝ} (h : Cells G x r β B)
    (hb : B ≤ L) (hβ : 2 * β ≤ L) : GridData x r β G.amp L G := by
  have hp : 0 ≤ wh n ^ 8 := pow_nonneg (pow_nonneg zero_le_two n) 8
  have hs (i : Cell d n) :
      tsupport (G.bump i) ⊆ closedBall (G.center i) (2 * β / wh n ^ 8) :=
    closure_minimal (Function.support_subset_iff'.mpr (fun _ hy => h.out i _ hy))
      isClosed_closedBall
  refine ⟨rfl, fun i => (h.reg i).of_le (by simp), h.le, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y
    have h1 := h.jets i 1 (Nat.succ_pos d) y
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hb hp)
  · intro i j hij
    exact (h.sep hij).mono (hs i) (hs j)
  · intro i
    refine (hs i).trans (closedBall_subset_closedBall ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hβ (inv_nonneg.mpr hp)
  · intro i y hy
    apply h.core i y
    rw [mem_closedBall, div_eq_mul_inv]
    exact hy.le
  · exact fun i => (hs i).trans (h.subset i)

end HTFamily.F

