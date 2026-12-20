import Peak.LPoint
import Peak.LAgreement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Thresholds and representatives at an occupied mask

The representative depends only on the near pattern. Disjointness of
different Jacobian intervals is never required.
-/
noncomputable section
namespace Peak.Layer
open scoped Classical

variable {d : Shape} {ι : Type} [Fintype ι] {q n k : ℕ}

def threshold (d : Shape) (j : ℕ) : ℝ := level j ^ ((d.p:ℝ)⁻¹)

theorem threshold_pos (d : Shape) (j : ℕ) : 0 < threshold d j :=
  Real.rpow_pos_of_pos (level_pos j) _

theorem threshold_le (d : Shape) (j : ℕ) : threshold d j ≤ 1 :=
  Real.rpow_le_one (level_pos j).le (level_le j) (by positivity)

theorem threshold_pow (d : Shape) (j : ℕ) : threshold d j ^ d.p = level j :=
  Real.rpow_inv_natCast_pow (level_pos j).le (NeZero.ne _)

theorem mask_abs (G : Grid d n) (f : ι → D d) (l : Key ι q) (k : ℕ) (y : E d) :
    |mask G f l k y| ≤ 1 :=
  (abs_of_nonneg (mask_mem G f l k y).1).trans_le (mask_mem G f l k y).2

variable {G : Grid d n} {f : ι → D d} {l : Key ι q} {y : E d}

theorem mask_floor (h : mask G f l k y ≠ 0) : 1/2 ≤ G.total y :=
  base_floor (value_nonzero h).1

theorem mask_low (i : ι) (h : mask G f l k y ≠ 0) :
    threshold d (l.2 i).val ^ d.p ≤ jac (f i) y := by
  rw [threshold_pow]
  exact hat_lower ((value_nonzero h).2.2 i)

theorem mask_high (i : ι) (h : mask G f l k y ≠ 0) (ht : threshold d (l.2 i).val < 1) :
    jac (f i) y ≤ 4 * threshold d (l.2 i).val ^ d.p := by
  rw [threshold_pow]
  refine hat_upper ((value_nonzero h).2.2 i) ?_
  rw [←threshold_pow d]
  exact pow_lt_one₀ (threshold_pos _ _).le ht (NeZero.ne _)

theorem mask_gates (h : mask G f l k y ≠ 0) :
    ∀ p, gate (l.1 p) (input n k f y p) ≠ 0 := (value_nonzero h).2.1

end Peak.Layer
