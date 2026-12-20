import Orbit.RBase
import Orbit.MxInterface

/-! # From compact marks to the weighted orbit
The positive bump mass supplies a positive level set for the first
diagonal density. This remains true after removal of null sets. -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory Filter

variable {d : Shape} {G : Type} [Group G] {a : G →* Maps d}
  {N : ℕ → ℕ} {gr : ∀ m, Grid d (N m)} {R : ℝ}
  (P : Marked d G a N gr R)

private theorem density_mass (c : ℝ) (hc : 0 < c) :
    0 < P.μ {y | c / 4 ≤ c * (P.B 1 y)^2} := by
  by_contra! hn
  have hz := nonpos_iff_eq_zero.mp hn
  have h : ∀ᵐ y ∂P.μ, ¬ c / 4 ≤ c * (P.B 1 y)^2 := by
    rw [ae_iff]
    simpa only [not_not] using hz
  have he : (fun y => max 0 (2 * P.B 1 y - 1) * (P.B 1 y)^2) =ᵐ[P.μ]
      (fun _ => (0:ℝ)) := by
    filter_upwards [h] with y hy
    have hq : (P.B 1 y)^2 < 1 / 4 := by
      apply lt_of_mul_lt_mul_left _ hc.le
      simpa only [← mul_div_assoc, mul_one] using lt_of_not_ge hy
    have ht : 2 * P.B 1 y - 1 ≤ 0 := by nlinarith
    rw [max_eq_left ht,zero_mul]
  have hp := P.mass
  rw [integral_congr_ae he, integral_zero] at hp
  exact (lt_irrefl _ hp)

private theorem density_bound {c : ℝ} (hc : 0 ≤ c) (b : G) (y : P.Y) :
    |c * (P.B b y)^2| ≤ c := by
  rw [abs_of_nonneg (mul_nonneg hc (sq_nonneg _))]
  exact mul_le_of_le_one_right hc (by simpa using (sq_le_sq.mpr (by
    simpa using P.B_bound b y : |P.B b y| ≤ |(1 : ℝ)|)))

def world {amp : ℝ} (ha : 0 < amp) : World d G P.Y P.μ := by
  let c := amp^2 / (2 * (d.p : ℝ))
  have hp : 0 < (d.p : ℝ) := Nat.cast_pos.mpr d.hn
  have hc : 0 < c := div_pos (pow_pos ha 2) (mul_pos zero_lt_two hp)
  exact {
    T := P.T
    T_one := P.T_one
    T_mul := P.T_mul
    T_cont := P.T_cont
    A := P.A
    A_cont := P.A_cont
    A_pos := P.A_pos
    A_mul := P.A_mul
    A_one := P.A_one
    A_bound := P.A_bound
    change := P.change
    tie := P.tie
    tie_meas := P.tie_meas
    tie_equiv := P.tie_equiv
    tie_left := fun g b c => P.tie_left.mono fun _ hy => hy g b c
    tie_shift := fun g b c => Eventually.of_forall fun y => P.tie_shift y g b c
    tie_T := fun b c => P.tie_T.mono fun _ hy => hy b c
    tie_A := fun b c => P.tie_A.mono fun _ hy => hy b c
    tag := P.E
    tag_eq := fun b c => (P.E_binary b c).mono fun _ hy => ⟨fun h => h, hy.resolve_right⟩
    weight := fun b => ⟨fun y => c * (P.B b y)^2,
      continuous_const.mul ((P.B b).continuous.pow 2)⟩
    bound := ⟨c,hc.le,fun b => Eventually.of_forall fun y =>
      le_trans (le_abs_self _) (density_bound P hc.le b y)⟩
    b_bounds := ⟨c/4,c,by positivity,hc,density_mass P c hc,density_bound P hc.le 1⟩ }

end HTOrbit.R
