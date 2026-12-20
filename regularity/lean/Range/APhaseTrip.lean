import Range.APhaseDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A trip between two lattice sites. The shared coordinate stays off the
integer lattice while the private coordinates move and conversely. -/
noncomputable section
namespace HTRange.A.Phase

abbrev Site (d : ℕ) := (Fin d → ℕ) × ℕ
abbrev Vec (d : ℕ) := (Fin d → ℝ) × ℝ

variable {d : ℕ}

def point (u : Site d) : Vec d := (fun i => (u.1 i : ℝ), u.2)

def Sep (x y : Vec d) : Prop :=
  (∃ i, 1/4 ≤ |x.1 i - y.1 i|) ∨ 1/4 ≤ |x.2 - y.2|

lemma Sep.symm {x y : Vec d} (h : Sep x y) : Sep y x := by
  rcases h with ⟨i,hi⟩ | h
  · exact Or.inl ⟨i, by rwa [abs_sub_comm]⟩
  · exact Or.inr (by rwa [abs_sub_comm])

def step (a t : ℝ) : ℝ := min (max (4*t-a) 0) 1

lemma step_lo (a t : ℝ) : 0 ≤ step a t :=
  le_min (le_max_right _ _) zero_le_one

lemma step_hi (a t : ℝ) : step a t ≤ 1 := min_le_right _ _

lemma step_mono {a b : ℝ} (h : a ≤ b) (t : ℝ) : step b t ≤ step a t :=
  min_le_min (max_le_max (sub_le_sub_left h _) le_rfl) le_rfl

lemma step_zero {a t : ℝ} (h : 4*t ≤ a) : step a t = 0 := by
  rw [step, max_eq_right (sub_nonpos.mpr h), min_eq_left zero_le_one]

lemma step_one {a t : ℝ} (h : a+1 ≤ 4*t) : step a t = 1 := by
  exact min_eq_right ((show 1 ≤ 4*t-a by linarith).trans (le_max_left _ _))

lemma step_lip (a s t : ℝ) : |step a s - step a t| ≤ 4*|s-t| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    · simp
  · simp

def leg (u w : ℕ) (a b c t : ℝ) : ℝ :=
  (u:ℝ) + step a t * ((w:ℝ)-u) + (step b t - step c t) / 4

def trip (u w : Site d) (t : ℝ) : Vec d :=
  (fun i => leg (u.1 i) (w.1 i) 1 1 3 t, leg u.2 w.2 2 0 2 t)

lemma trip_start (u w : Site d) {t : ℝ} (h : t ≤ 0) : trip u w t = point u := by
  have hz (a : ℝ) (ha : 0 ≤ a) : step a t = 0 := step_zero (by linarith)
  simp [trip, leg, point, hz 0 le_rfl, hz 1 (by norm_num), hz 2 (by norm_num), hz 3 (by norm_num)]

lemma trip_end (u w : Site d) {t : ℝ} (h : 1 ≤ t) : trip u w t = point w := by
  have hz (a : ℝ) (ha : a ≤ 3) : step a t = 1 := step_one (by linarith)
  simp [trip, leg, point, hz 0 (by norm_num), hz 1 (by norm_num), hz 2 (by norm_num), hz 3 le_rfl]

lemma leg_bounds {u w N : ℕ} (hu : u ≤ N) (hw : w ≤ N) (a b c t : ℝ) (hbc : b ≤ c) :
    0 ≤ leg u w a b c t ∧ leg u w a b c t ≤ N + (1/4 : ℝ) := by
  have h0 := step_lo a t
  have h1 := sub_nonneg.mpr (step_hi a t)
  have hz : 0 ≤ (u:ℝ) := by positivity
  have hw' : 0 ≤ (w:ℝ) := by positivity
  have huN : (u:ℝ) ≤ N := by exact_mod_cast hu
  have hwN : (w:ℝ) ≤ N := by exact_mod_cast hw
  unfold leg
  constructor
  · linarith only [mul_nonneg h1 hz, mul_nonneg h0 hw', step_mono hbc t]
  · linarith only [mul_le_mul_of_nonneg_left huN h1,
      mul_le_mul_of_nonneg_left hwN h0, step_hi b t, step_lo c t]

lemma leg_lip {u w N : ℕ} (hu : u ≤ N) (hw : w ≤ N) (a b c s t : ℝ) :
    |leg u w a b c s - leg u w a b c t| ≤ (4*(N:ℝ)+2)*|s-t| := by
  have hN : |(w:ℝ)-u| ≤ N := by
    have huN : (u:ℝ) ≤ N := by exact_mod_cast hu
    have hwN : (w:ℝ) ≤ N := by exact_mod_cast hw
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) w],
      by linarith [Nat.cast_nonneg (α := ℝ) u]⟩
  have h1 : |(step a s - step a t)*((w:ℝ)-u)| ≤ 4*|s-t| * N := by
    rw [abs_mul]
    exact mul_le_mul (step_lip a s t) hN (abs_nonneg _) (by positivity)
  have h2 := abs_le.mp (step_lip b s t)
  have h3 := abs_le.mp (step_lip c s t)
  unfold leg
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h1, h2, h3]


private lemma far_nat {i j : ℕ} (h : i ≠ j) {x : ℝ} (hx : |x-i| ≤ 1/4) :
    1/4 ≤ |x-j| := by
  rcases lt_or_gt_of_ne h with hl | hl
  · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast hl
    linarith only [(abs_le.mp hx).2, hh, neg_le_abs (x-(j:ℝ))]
  · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast hl
    linarith only [(abs_le.mp hx).1, hh, le_abs_self (x-(j:ℝ))]

private lemma far_quarter (i j : ℕ) : 1/4 ≤ |(i:ℝ)+1/4-j| := by
  by_cases h : i = j
  · rw [h, add_sub_cancel_left, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  exact far_nat h (by norm_num)

private lemma sep_near {u z : Site d} (hu : u ≠ z) {v : Vec d}
    (hp : ∀ i, |v.1 i - u.1 i| ≤ 1/4) (hs : |v.2 - u.2| ≤ 1/4) :
    Sep v (point z) := by
  by_cases he : u.2 = z.2
  · have h : ¬∀ i, u.1 i = z.1 i := fun hp' => hu (Prod.ext (funext hp') he)
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Or.inl ⟨i, far_nat hi (hp i)⟩
  exact Or.inr (far_nat he hs)

/-- One of the two coordinates excludes all the possible stationary sites
during the middle legs, even if the segment crosses another lattice site. -/
lemma trip_sep (hd : 0 < d) {u w z : Site d} (hu : u ≠ z) (hw : w ≠ z)
    (t : ℝ) : Sep (trip u w t) (point z) := by
  rcases le_total (4*t) 1 with h | h
  · have h1 : step 1 t = 0 := step_zero h
    have h2 : step 2 t = 0 := step_zero (by linarith)
    have h3 : step 3 t = 0 := step_zero (by linarith)
    refine sep_near hu (fun _ => ?_) ?_
    · simp [trip,leg,h1,h3]
    · simp only [trip,leg,h2]
      apply abs_le.mpr
      constructor <;> linarith only [step_lo 0 t, step_hi 0 t]
  rcases le_total (4*t) 2 with h' | h'
  · have h0 : step 0 t = 1 := step_one (by linarith)
    have h2 : step 2 t = 0 := step_zero h'
    right
    simpa [trip,leg,point,h0,h2] using far_quarter u.2 z.2
  rcases le_total (4*t) 3 with h'' | h''
  · have h1 : step 1 t = 1 := step_one (by linarith)
    have h3 : step 3 t = 0 := step_zero h''
    let i : Fin d := ⟨0,hd⟩
    refine Or.inl ⟨i, ?_⟩
    simpa [trip,leg,point,h1,h3] using far_quarter (w.1 i) (z.1 i)
  have h0 : step 0 t = 1 := step_one (by linarith)
  have h1 : step 1 t = 1 := step_one (by linarith)
  have h2 : step 2 t = 1 := step_one (by linarith)
  refine sep_near hw (fun _ => ?_) ?_
  · simp only [trip,leg,h1]
    apply abs_le.mpr
    constructor <;> linarith only [step_lo 3 t, step_hi 3 t]
  · simp [trip,leg,h0,h2]

end HTRange.A.Phase
