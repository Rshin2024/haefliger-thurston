import SmoothCollar
/-!
# An exact cutoff criterion on actual smooth vector fields on Euclidean space

The balls are closed, centered at zero, with arbitrary real positive radii.
The degree-two CE chains and their differential have rational coefficients.
The coefficient algebra consists of all C∞ functions, without completion.
-/

noncomputable section
open Metric Filter Topology
open HaefligerThurston.Sharp HaefligerThurston.WeightedCE.Grading
namespace HaefligerThurston.Smooth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def inclusion (ι : Type) [Fintype ι] [DecidableEq ι] {r R : ℝ} (h : r < R) :
    GradedMap (Laurent.grading (region ι r)) (Laurent.grading (region ι R)) :=
  Laurent.compare (region ι R) (region ι r) (by
    intro X hx i x ha
    exact out hx _ (h.trans ha))

omit [DecidableEq ι] in
lemma bump_square {r R : ℝ} (hr : 0 < r) (h : r < R) :
    (strip (ι:=ι) hr h) * strip hr h ≠ 0 := by
  intro e
  have hz := congrArg (value (0 : Space ι)) e
  rw [map_mul,strip_one _ _ (by simpa using hr.le),map_zero,one_mul] at hz
  exact one_ne_zero hz

lemma bump_axis (i : ι) {r R : ℝ} (hr : 0 < r) (h : r < R) :
    axis i (strip hr h) ∈ onBall ι R := by
  intro j x hx
  unfold axis
  split
  · exact strip_zero _ _ hx.le
  · exact map_zero _

/-- The inclusion and cutoff map on the actual CE two-chains of compactly
supported smooth vector fields has zero map on second homology exactly
in the stated range. The parameters b,d are lower and M,N upper cutoffs. -/
theorem exact_window (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {r R : ℝ} (hr : 0 < r) (h : r < R) {b d M N : ℕ}
    (_hb : 1 ≤ b) (hd : b ≤ d) (_hN : d < N) (_hM : b < M) (hMN : M ≤ N) :
    KillsTwo (inclusion ι h) d b N M ↔
      M ≤ d ∨ (2*b ≤ d ∧ M+b ≤ max N (2*d)) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let w := r / 2
  let x := (3*r+R)/4
  let y := (r+R)/2
  let z := (r+3*R)/4
  have hw : 0 < w := by unfold w;linarith
  have hw' : w < r := by unfold w;linarith
  have hx : r < x := by unfold x;linarith
  have hy : x < y := by unfold x y;linarith
  have hz : y < z := by unfold y z;linarith
  have hz' : z < R := by unfold z;linarith
  have hu : 0 < w / 2 := by linarith
  have hu' : w / 2 < w := by linarith
  exact Laurent.sharp_window (collar ι hw hw') (collar ι hr hx) (collar ι (hr.trans hx) hy)
    (collar ι ((hr.trans hx).trans hy) hz) (collar ι (((hr.trans hx).trans hy).trans hz) hz')
    (bump_axis i hu hu') (bump_square hu hu') hd hMN

end HaefligerThurston.Smooth
