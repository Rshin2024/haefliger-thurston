import Gap.LQuad
import Gap.GInterval
import Gap.GSupport

/-!
# Sampling interval means by finitely many linear measurements

For N at least one, every averaging window that meets the support starts
in K. The quadrature on this single compact interval works for every
input of the specified support, with no continuity required of the input.
-/
noncomputable section
namespace Gap.Local
open MeasureTheory
open scoped InnerProductSpace

variable {N ε : ℝ}

theorem B_interval (hN : 1 ≤ N) (x : H) (hx : Inside x) :
    B N x x = ∫ u in K, ⟪x, interval N u⟫_ℝ ^ 2 := by
  have hz (u : ℝ) (hu : u ∉ K) : mean N x u ^ 2 = 0 := by
    rw [mean_zero hN x hx hu]
    norm_num
  calc
    _ = ∫ u, mean N x u ^ 2 := by simp only [B,pow_two]
    _ = ∫ u in K, mean N x u ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = _ := by simp_rw [mean_inner]

def samplesOfQuad (hN : 1 ≤ N) (Q : Quad (interval N) ε) : Samples N ε where
  J := Q.J
  fin := Q.fin
  u := Q.u
  q := Q.q
  pos := Q.pos
  approx x hx := by
    rw [B_interval hN x hx]
    simp_rw [mean_inner]
    exact Q.approx x

/-- A single finite, nonnegative list controls the low mode for all supported inputs. -/
theorem samples {N ε : ℝ} (hN : 1 ≤ N) (he : 0 < ε) :
    Nonempty (Samples N ε) := by
  obtain ⟨Q⟩ := quadrature (interval N) (interval_continuous N) he
  exact ⟨samplesOfQuad hN Q⟩

#print axioms samples

end Gap.Local
