import Range.Address
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From integer grid addresses to barycentric coordinates. -/
noncomputable section
namespace HTRange.S
open FiniteTransport

variable {p B : ℕ}

/-- One step of the barycentric parameterization of a cube. -/
def headPoint (t : Set.Icc (0 : ℝ) 1) (v : Δ p) : Δ (p+1) := by
  refine ⟨Fin.cons (1 - t.val) (fun i => t.val * v.val i), ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact sub_nonneg.mpr t.property.2
    | succ i =>
      rw [Fin.cons_succ]
      exact mul_nonneg t.property.1 (v.property.1 i)
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, ← Finset.mul_sum, v.property.2, mul_one, sub_add_cancel]

theorem headPoint_zero (t : Set.Icc (0 : ℝ) 1) (v : Δ p) :
    (headPoint t v).val 0 = 1 - t.val := rfl

theorem headPoint_succ (t : Set.Icc (0 : ℝ) 1) (v : Δ p) (i : Fin (p+1)) :
    (headPoint t v).val i.succ = t.val * v.val i :=
  by simp only [headPoint, Fin.cons_succ]

def cubePoint : {p : ℕ} → (Fin p → Set.Icc (0 : ℝ) 1) → Δ p
  | 0, _ => stdSimplex.vertex 0
  | _+1, v => headPoint (v 0) (cubePoint (Fin.tail v))

/-- Clipping only affects addresses outside the grid. -/
def digit (B : ℕ) (a : Addr p) (i : Fin p) : Set.Icc (0 : ℝ) 1 :=
  ⟨min 1 ((a.2 i : ℝ) / (B : ℝ)^a.1), le_min zero_le_one (by positivity), min_le_left _ _⟩

def point (B : ℕ) (a : Addr p) : Δ p := cubePoint (digit B a)

/-- The number of initial ones gives the index of a cube corner's image. -/
def leading : {p : ℕ} → (Fin p → ℕ) → Fin (p+1)
  | 0, _ => 0
  | _+1, v => if v 0 = 1 then (leading (Fin.tail v)).succ else 0

theorem leading_zero (p : ℕ) : leading (0 : Fin p → ℕ) = 0 := by
  cases p <;> simp [leading]

theorem leading_cons (v : Fin p → ℕ) : leading (Fin.cons 1 v) = (leading v).succ := by
  simp [leading]

private theorem cube_corner (v : Fin p → ℕ) (hv : ∀ i, v i ≤ 1)
    (u : Fin p → Set.Icc (0 : ℝ) 1) (hu : ∀ i, (u i).val = (v i : ℝ)) :
    cubePoint u = stdSimplex.vertex (leading v) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have ht := ih (Fin.tail v) (fun i => hv i.succ) (Fin.tail u) (fun i => hu i.succ)
    rw [cubePoint, leading, ht]
    apply Subtype.ext
    funext i
    by_cases h : v 0 = 1
    · simp only [h, ↓reduceIte]
      cases i using Fin.cases with
      | zero => simp [headPoint_zero, hu, h, stdSimplex.vertex]
      | succ i => simp [headPoint_succ, hu, h, stdSimplex.vertex, Pi.single_apply]
    · have h0 : v 0 = 0 := by have := hv 0; omega
      simp only [h, ↓reduceIte]
      cases i using Fin.cases with
      | zero => simp [headPoint_zero, hu, h0, stdSimplex.vertex]
      | succ i => simp [headPoint_succ, hu, h0, stdSimplex.vertex, Pi.single_apply]

theorem point_corner (v : Fin p → ℕ) (hv : ∀ i, v i ≤ 1) :
    point B (0,v) = stdSimplex.vertex (leading v) := by
  apply cube_corner v hv
  intro i
  have hi : (v i : ℝ) ≤ 1 := by exact_mod_cast hv i
  simp [digit, min_eq_right hi]

end HTRange.S
