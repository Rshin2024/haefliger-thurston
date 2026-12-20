import Orbit.WPointDef
import Orbit.WAvgs
import Orbit.WSInterface
import Orbit.WDyad
import Orbit.FTotal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Bandwise comparison of the phase covariance with the continuous proximity mark. -/
noncomputable section
namespace HTOrbit.W.Point
open HTOrbit.W

variable {d : Shape} {n : ℕ} {C η : ℝ} {Ω : Type} [Fintype Ω]
    {u : Fin n → Ω → Tone d}

def coeff (d : Shape) : ℝ := (2*(d.p:ℝ))⁻¹

lemma coeff_nonneg (d : Shape) : 0 ≤ coeff d := by unfold coeff; positivity

lemma coeff_le (d : Shape) : coeff d ≤ 1 := by
  have hp : (2:ℝ) ≤ d.p := by exact_mod_cast d.hp
  exact inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2*(d.p:ℝ))

def pair (u : Fin n → Ω → Tone d) (i : Fin d.p) (x y : E d) (k : Fin n) :=
  avg (fun b => (u k b).eval i x * (u k b).eval i y)

def noise (u : Fin n → Ω → Tone d) (i : Fin d.p) (x y : E d) (k : Fin n) :=
  if 1 ≤ band n k.val * dist x y then |pair u i x y k| else 0

lemma noise_le (hu : ToneLaw n C η u) (i : Fin d.p) {x y : E d} (hd : dist x y ≤ C) :
    avg (noise u i x y) ≤ η := hu.far i i x y hd

lemma noise_nonneg (u : Fin n → Ω → Tone d) (i : Fin d.p) (x y : E d) (k : Fin n) :
    0 ≤ noise u i x y k := by
  unfold noise
  split
  · exact abs_nonneg _
  · exact le_rfl

private lemma phase_abs (t : Tone d) (i : Fin d.p) (x : E d) : |t.eval i x| ≤ 1 := by
  unfold Tone.eval
  split
  · exact Real.abs_cos_le_one _
  · simp

private lemma phase_diff {t : Tone d} (ht : Valid n t) (i : Fin d.p) (x y : E d) :
    |t.eval i x - t.eval i y| ≤ 2 * (band n t.band * dist x y) := by
  have hρ : 0 ≤ t.ρ := (pow_nonneg (by unfold wh; positivity) 10).trans ht.low
  by_cases hi : i = t.color
  · simp only [Tone.eval, ite_eq_left hi]
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [add_sub_add_right_eq_sub, ← mul_sub, ← inner_sub_right, abs_mul,
      abs_of_nonneg hρ, ← mul_assoc]
    refine mul_le_mul ht.ceil ?_ (abs_nonneg _) (hρ.trans ht.ceil)
    simpa only [ht.unit, one_mul, dist_eq_norm] using abs_real_inner_le_norm t.θ (x-y)
  · simp only [Tone.eval, ite_eq_right hi, sub_self, abs_zero]
    unfold band wh
    positivity

private lemma pair_diff [Nonempty Ω] (hu : ToneLaw n C η u) (i : Fin d.p)
    (x y : E d) (k : Fin n) :
    |pair u i x y k - coeff d| ≤ 2 * (band n k.val * dist x y) := by
  rw [pair, coeff, ← hu.energy k i x]
  apply avg_sub_le
  intro b
  rw [sq, ← mul_sub, abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (phase_abs _ _ _)).trans
  rw [abs_sub_comm]
  simpa only [hu.idx] using phase_diff (hu.valid k b) i x y

lemma near_range (n k : ℕ) (x y : E d) :
    0 ≤ near n k x y ∧ near n k x y ≤ 1 := by
  unfold near
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by unfold band wh; positivity))⟩

lemma near_large (n k : ℕ) (x y : E d) (h : ¬band n k * dist x y ≤ (n:ℝ)+1) :
    near n k x y = 0 := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hp).mpr
    (by rw [one_mul]; exact (lt_of_not_ge h).le)))

lemma coeff_near (n k : ℕ) (x y : E d) :
    |coeff d * near n k x y| ≤ 1 := by
  obtain ⟨h0,h1⟩ := near_range n k x y
  rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (coeff_nonneg d)]
  exact (mul_le_of_le_one_right (coeff_nonneg d) h1).trans (coeff_le d)

/-- For nearby phases subtract the exact energy. Otherwise keep the
actual absolute covariance and charge only the possible transition band. -/
lemma pair_loss [Nonempty Ω] (hu : ToneLaw n C η u) (i : Fin d.p)
    (x y : E d) (k : Fin n) :
    |pair u i x y k - coeff d * near n k.val x y| ≤
      noise u i x y k + bandLoss n k.val (dist x y) := by
  have hs : 0 ≤ band n k.val * dist x y := by unfold band wh; positivity
  by_cases h : band n k.val * dist x y < 1
  · have h1 : 1 - near n k.val x y ≤ band n k.val * dist x y := by
      have he := div_le_self hs (by simp : 1 ≤ (n:ℝ)+1)
      exact sub_le_comm.mp ((sub_le_sub_left he _).trans (le_max_right 0 _))
    have h2 : |coeff d - coeff d * near n k.val x y| ≤ band n k.val * dist x y := by
      have hn := sub_nonneg.mpr (near_range n k.val x y).2
      rw [show coeff d - coeff d * near n k.val x y =
        coeff d * (1 - near n k.val x y) by ring, abs_mul,
        abs_of_nonneg (coeff_nonneg d), abs_of_nonneg hn]
      exact (mul_le_of_le_one_left hn (coeff_le d)).trans h1
    rw [noise, ite_eq_right (not_le.mpr h), zero_add, bandLoss, ite_eq_left h]
    have he := abs_sub_le (pair u i x y k) (coeff d) (coeff d * near n k.val x y)
    linarith only [pair_diff hu i x y k, h2, he]
  · rw [noise, ite_eq_left (le_of_not_gt h), bandLoss, ite_eq_right h]
    split
    · exact (abs_sub _ _).trans (add_le_add le_rfl (coeff_near n k.val x y))
    · rename_i hg
      rw [near_large _ _ x y hg, mul_zero, sub_zero, add_zero]

end HTOrbit.W.Point
