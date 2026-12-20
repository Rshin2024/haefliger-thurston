import Orbit.SComponent
import Orbit.SLinear
import Orbit.SReindex
import Orbit.SCos
import Orbit.SLac
import Orbit.SPhase
import Orbit.SVector

/-! # Finite near-axis tone laws
Resampling a single coordinate gives a geometric sum. The selected
coordinate depends only on the displacement being tested. -/
noncomputable section
namespace HTOrbit
open Filter

namespace S
variable {d : Shape} {m n : ℕ} {δ C L η : ℝ}

theorem grid_decay [NeZero m] (i : I d) (z : E d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hL : 0 ≤ L) (hm : L * ‖z‖ ≤ (m : ℝ)) :
    |gridMean m δ L i z| * (L * ‖z‖) ≤ (d.n : ℝ) / δ * 8 := by
  obtain ⟨j,hj,hj'⟩ := component d z
  have habs : |L * δ * z j| = L * δ * |z j| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hL hδ.le)]
  have hb : |L * δ * z j| ≤ (m : ℝ) := by
    rw [habs]
    exact (mul_le_mul (mul_le_of_le_one_right hL hδ') hj' (abs_nonneg _) hL).trans hm
  have hraw : |gridMean m δ L i z| * |L * δ * z j| ≤ 8 := by
    rw [gridMean, avg_update _ j]
    apply avg_mul_bound (abs_nonneg _)
    intro v
    obtain ⟨a,ha⟩ := linear_freq δ L i j z v
    simp_rw [ha]
    exact cos_bound hb
  have hp : L * ‖z‖ ≤ (d.n : ℝ)/δ * |L * δ * z j| := by
    rw [habs]
    refine (mul_le_mul_of_nonneg_left hj hL).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hraw (by positivity)

theorem grid_far (d : Shape) [NeZero m] (hn : 0 < n)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hm : wh n ^ 11 * C ≤ (m : ℝ))
    (he : (4 * ((d.n:ℝ) / δ * 8)) / (n:ℝ) ≤ η) :
    Far C η n (fun i => vec (d := d) (m := m) δ i) := by
  intro i z hz
  refine (lac hn (by positivity : 0 ≤ (d.n:ℝ) / δ * 8) (norm_nonneg z)
    (fun k => gridMean m δ (band n k.val) i z) ?_).trans he
  intro k
  have hpos : 0 ≤ band n k.val := by unfold band wh; positivity
  have hupper : band n k.val ≤ wh n ^ 11 := by
    rw [band, pow_succ (wh n) 10]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k.isLt.le) (by unfold wh; positivity)
  exact grid_decay i z hδ hδ' hpos
    ((mul_le_mul hupper hz (norm_nonneg _) (hpos.trans hupper)).trans hm)

theorem law_at (d : Shape) (hn : 0 < n) (hC : 1 ≤ C) (hη : 0 < η)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hδv : ∀ (m : ℕ) (i : I d) (v : Sample d m),
      1 ≤ ‖vec δ i v‖ ∧ ‖vec δ i v‖ ≤ 2 ∧ ‖dir (vec δ i v) - basis i‖ ≤ η)
    (he : (4 * ((d.n:ℝ) / δ * 8)) / (n:ℝ) ≤ η) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (u : Fin n → Ω → Tone d), ToneLaw n C η u := by
  obtain ⟨m,hm⟩ := exists_nat_gt (wh n ^ 11 * C)
  have hm0 : 0 < (m : ℝ) := (mul_pos (by unfold wh; positivity)
    (zero_lt_one.trans_le hC)).trans hm
  let _ : NeZero m := ⟨(show 0 < m by exact_mod_cast hm0).ne'⟩
  exact S.phase_law (fun i => S.vec (d := d) (m := m) δ i) hη
    (hδv m) (S.grid_far d hn hδ hδ' hm.le he)

end S

theorem tone_exists (d : Shape) : ToneExists d := by
  intro C η hC hη
  obtain ⟨δ,hδ,hδ',hδv⟩ := S.vector_exists d hη
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * ((d.n:ℝ)/δ * 8) / η)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have he : 4*((d.n:ℝ)/δ * 8) / (n : ℝ) ≤ η := by
    rw [div_le_iff₀ hn0, mul_comm η]
    exact (div_le_iff₀ hη).mp (hN.le.trans hk)
  exact S.law_at d (by omega) hC hη hδ hδ' hδv he

/-- The axis and far-band errors can both be made ≤ η as soon as
the band count is at least 64 times the squared dimension over η². -/
theorem tone_exists_at (d : Shape) {n : ℕ} {C η : ℝ} (hC : 1 ≤ C)
    (hη : 0 < η) (hη' : η ≤ 1) (h : 64 * (d.n:ℝ)^2 ≤ n * η^2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (u : Fin n → Ω → Tone d), ToneLaw n C η u := by
  have hd : (2:ℝ) ≤ d.n := by exact_mod_cast d.two
  have hd0 : (0:ℝ) < d.n := by linarith
  have hn : 0 < n := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at h
    exact (not_le_of_gt (by positivity)) h
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  let δ := η / (2 * (d.n:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have eq : 2 * (δ * d.n) = η := by unfold δ; field_simp
  refine S.law_at d hn hC hη hδ hδ' (S.vector_grid d hδ ?_ eq.le) ?_
  · linarith
  · unfold δ
    rw [div_le_iff₀ hn0]
    field_simp
    linarith only [h]

end HTOrbit
