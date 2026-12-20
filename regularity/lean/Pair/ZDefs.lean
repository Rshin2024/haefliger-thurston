import Pair.WAnalytic

/-! The skew comparison in one tensor slot, using the unnormalized frequency. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter
open scoped Topology ContDiff

variable {d : Shape} {n : ℕ}

def zScale (b : D d) (j : I d) (W : Mask d) : Mask d :=
  fun k x q => trans (fderiv ℝ (b : E d → E d) x) q.val j * W k x q

def zTerm (f : Scalar d) (b : D d) (t : Tone d) (i : Fin d.p)
    (w c : Scalar d) (j k : I d) (x : E d) : ℝ :=
  w x * c x * t.eval i (b x) *
    (fderiv ℝ f x (basis j) * trans (fderiv ℝ (b : E d → E d) x) t.q.val k -
     fderiv ℝ f x (basis k) * trans (fderiv ℝ (b : E d → E d) x) t.q.val j)

def zObs (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p) (g b : D d)
    (W : Mask d) (l : Ind d) (j : I d) : ℝ :=
  ∫ x, form g x l * G.read z i b (zScale b j W) x

structure ZSlow (N : ℕ → ℕ) (W : ℕ → Mask d) : Prop where
  bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ m k, k < N m → ∀ x q, |W m k x q| ≤ B
  lip : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
    ∀ m k, k < N m → ∀ x y q,
      |W m k x q - W m k y q| ≤ η m * band (N m) k * dist x y

end HTPair
