import Orbit.VLowBasic
import Orbit.VMatrixBase
import Orbit.VMass

/-! The low-row contribution is a measurable compatible matrix.
Moving its squared entries by mass transport needs only a bound on each row. -/

noncomputable section
namespace HTOrbit.V
open MeasureTheory
open scoped ENNReal Classical

variable {G : Type} [Group G] [Countable G] {s : Space G}
    {U : ∀ x : s.X, s.O x → H (s.O x)}
    {P : ∀ x : s.X, H (s.O x) →L[ℝ] H (s.O x)}

private theorem low_inner_eq {ι : Type} (v : H ι) (Q : H ι →L[ℝ] H ι) (b : ι) :
    inner ℝ v (Q (δ b)) = ∑' a : ι, v a * entry Q a b :=
  inner_tsum v (Q (δ b))

def lowEntry (s : Space G) (U : ∀ x : s.X, s.O x → H (s.O x))
    (P : ∀ x : s.X, H (s.O x) →L[ℝ] H (s.O x)) (E : Set s.X)
    (x : s.X) (a b : s.O x) : ℝ≥0∞ :=
  if s.T a.val x ∈ E then 0 else ENNReal.ofReal ((inner ℝ (U x a) (P x (δ b))) ^ 2)

theorem lowEntry_meas (E : Set s.X) (hE : MeasurableSet E)
    (hu : ∀ a b : G, Measurable (fun x => U x (s.rep x a) (s.rep x b)))
    (hP : Square s P) (a b : G) :
    Measurable (fun x => lowEntry s U P E x (s.rep x a) (s.rep x b)) := by
  have hi : Measurable (fun x => inner ℝ (U x (s.rep x a)) (P x (δ (s.rep x b)))) := by
    simp only [low_inner_eq]
    exact s.meas_tsum_real
      (fun x c => U x (s.rep x a) c * entry (P x) c (s.rep x b))
      fun c => (hu a c).mul (hP.meas c b)
  have he : MeasurableSet {x | s.T (s.rep x a).val x ∈ E} := by
    simp_rw [s.tie_T (s.rep_tie _ _)]
    exact (s.preserve a).measurable hE
  exact Measurable.ite he measurable_const (hi.pow_const 2).ennreal_ofReal

theorem lowEntry_reb (E : Set s.X)
    (hu : ∀ x g a b, U (s.T g x) (s.reb x g a) (s.reb x g b) = U x a b)
    (hP : Square s P) (x : s.X) (g : G) (a b : s.O x) :
    lowEntry s U P E (s.T g x) (s.reb x g a) (s.reb x g b) =
      lowEntry s U P E x a b := by
  have he : inner ℝ (U (s.T g x) (s.reb x g a)) (P (s.T g x) (δ (s.reb x g b))) =
      inner ℝ (U x a) (P x (δ b)) := by
    rw [low_inner_eq, low_inner_eq, ← (s.reb x g).tsum_eq]
    exact tsum_congr fun i => by rw [hu, hP.equiv]
  rw [lowEntry, lowEntry, s.reb_T, he]

theorem lowEntry_integral (E : Set s.X) (hE : MeasurableSet E)
    (hu : ∀ a b : G, Measurable (fun x => U x (s.rep x a) (s.rep x b)))
    (hr : ∀ x g a b, U (s.T g x) (s.reb x g a) (s.reb x g b) = U x a b)
    (hP : Square s P) (hc : ∀ x, ‖P x‖ ≤ 1)
    (w : s.X → ℝ) (hb : ∀ x ∉ E, ‖U x (s.o x)‖ ^ 2 ≤ w x) :
    (∫⁻ x, ∑' u, lowEntry s U P E x u (s.o x) ∂s.μ) ≤
      ∫⁻ x, ENNReal.ofReal (w x) ∂s.μ := by
  rw [← s.mass (lowEntry s U P E) (lowEntry_meas E hE hu hP) (lowEntry_reb E hr hP)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ E
  · simp [lowEntry, s.o_val, s.T_one, hx]
  · simp only [lowEntry, s.o_val, s.T_one, ite_eq_right hx]
    exact (low_row_sum (U x (s.o x)) (hc x)).trans (ENNReal.ofReal_le_ofReal (hb x hx))

end HTOrbit.V
