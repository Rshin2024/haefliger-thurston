import Range.APhaseOrder

/-! Quantitative bounds in integer lattice units, and rescaling of time to
make the paths constant on both outer quarters of the phase interval. -/
noncomputable section
namespace HTRange.A.Phase
variable {d B L J : ℕ}

def clock (B : ℕ) (t : ℝ) : ℝ :=
  1 - (B:ℝ) + 2 * ((B:ℝ)+1) * (t-1/4)

lemma clock_begin {t : ℝ} (ht : t ≤ 1/4) : clock B t ≤ 1 - (B:ℝ) := by
  unfold clock
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht))

lemma clock_finish {t : ℝ} (ht : 3/4 ≤ t) : 2 ≤ clock B t := by
  have h : 1/2 ≤ t-1/4 := by linarith
  unfold clock
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * ((B:ℝ)+1) by positivity)]

lemma clock_dist (B : ℕ) (s t : ℝ) :
    |clock B s - clock B t| = (2*((B:ℝ)+1))*|s-t| := by
  rw [clock,clock,add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,
    abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*((B:ℝ)+1))]

namespace Sites

variable (S : Sites d B L J)

lemma begin_at {i : ℕ} (hi : i < B) {t : ℝ} (ht : t ≤ 1/4) :
    S.motion i (clock B t) = point (S.v i) := by
  have hc := clock_begin (B := B) ht
  have hi' : (i:ℝ)+1 ≤ B := by exact_mod_cast hi
  rw [S.early i (by linarith : clock B t ≤ 1)]
  exact trip_start _ _ (by linarith)

lemma finish_at {i : ℕ} (hi : i < B) {t : ℝ} (ht : 3/4 ≤ t) :
    S.motion i (clock B t) = point (S.v ((i+1)%B)) := by
  have hc := clock_finish (B := B) ht
  rw [S.late i (by linarith : 1 ≤ clock B t)]
  split
  · rename_i he
    rw [he,Nat.mod_self]
    exact trip_end _ _ (by linarith)
  · rw [Nat.mod_eq_of_lt (by omega : i+1 < B)]

private def Gap (L J : ℕ) (x y : Vec d) (r : ℝ) : Prop :=
  (∀ i, |x.1 i - y.1 i| ≤ (4*(L:ℝ)+2)*r) ∧ |x.2-y.2| ≤ (4*(J:ℝ)+2)*r

private lemma trip_gap (i j : ℕ) (s t : ℝ) :
    Gap L J (trip (S.v i) (S.v j) s) (trip (S.v i) (S.v j) t) |s-t| :=
  ⟨fun l => leg_lip (S.priv i l) (S.priv j l) 1 1 3 s t,
    leg_lip (S.shared i) (S.shared j) 2 0 2 s t⟩

private lemma add_bound {x y u v r t : ℝ} (hx : |x-y| ≤ r*t)
    (hu : |u-v| ≤ r*t) : |x+u-(y+v)| ≤ r*(2*t) := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hx hu).trans_eq (by ring))

private lemma motion_gap (i : ℕ) (s t : ℝ) :
    Gap L J (S.motion i s) (S.motion i t) (2 * |s-t|) := by
  have h1 := S.trip_gap i (i+1) (s+i) (t+i)
  rw [add_sub_add_right_eq_sub] at h1
  let q (v : ℝ) : Vec d :=
    if i+1 = B then trip (S.v B) (S.v 0) (v-1) - point (S.v B) else 0
  have h2 : Gap L J (q s) (q t) |s-t| := by
    by_cases h : i+1 = B
    · have ht := S.trip_gap B 0 (s-1) (t-1)
      rw [sub_sub_sub_cancel_right] at ht
      simp only [Gap, q, ite_eq_left h, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        sub_sub_sub_cancel_right]
      exact ht
    · simp only [Gap, q, ite_eq_right h, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
        sub_self, abs_zero]
      exact ⟨fun _ => by positivity, by positivity⟩
  exact ⟨fun l => add_bound (h1.1 l) (h2.1 l), add_bound h1.2 h2.2⟩

lemma motion_lip (i : ℕ) (s t : ℝ) :
    (∀ l, |(S.motion i s).1 l - (S.motion i t).1 l| ≤ (4*(L:ℝ)+2)*(2 * |s-t|)) ∧
    |(S.motion i s).2 - (S.motion i t).2| ≤ (4*(J:ℝ)+2)*(2 * |s-t|) :=
  S.motion_gap i s t

end Sites
end HTRange.A.Phase
