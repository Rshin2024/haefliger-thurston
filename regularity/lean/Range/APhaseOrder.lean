import Range.APhaseSites

/-! Stagger the lattice trips in descending order, then bring the last
digit back to zero. Only one digit travels at any time. -/

noncomputable section
namespace HTRange.A.Phase
namespace Sites

variable {d B L J : ℕ} (S : Sites d B L J)

def motion (i : ℕ) (s : ℝ) : Vec d :=
  trip (S.v i) (S.v (i+1)) (s+i) +
    (if i+1 = B then trip (S.v B) (S.v 0) (s-1) - point (S.v B) else 0)

lemma early (i : ℕ) {s : ℝ} (hs : s ≤ 1) :
    S.motion i s = trip (S.v i) (S.v (i+1)) (s+i) := by
  simp [motion, trip_start (S.v B) (S.v 0) (sub_nonpos.mpr hs)]

lemma late (i : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    S.motion i s =
      if i+1 = B then trip (S.v B) (S.v 0) (s-1) else point (S.v (i+1)) := by
  have ht : 1 ≤ s+(i:ℝ) := hs.trans (le_add_of_nonneg_right (by positivity))
  rw [motion,trip_end _ _ ht]
  split
  · rename_i he
    rw [he,add_sub_cancel]
  · exact add_zero _

private lemma stationary (hd : 0 < d) {u v : Site d} (hne : u ≠ v) :
    Sep (point u) (point v) := by
  simpa only [trip_start _ _ (le_refl (0 : ℝ))] using trip_sep hd hne hne 0

lemma motion_sep_lt (hd : 0 < d) {i j : ℕ} (hij : i < j) (hj : j < B) (s : ℝ) :
    Sep (S.motion i s) (S.motion j s) := by
  rcases le_total s 1 with hs | hs
  · rw [S.early i hs,S.early j hs]
    rcases le_total (s+(i:ℝ)) 0 with h | h
    · rw [trip_start _ _ h]
      exact (trip_sep hd (S.distinct (by omega) (by omega) (by omega))
        (S.distinct (by omega) (by omega) (by omega)) _).symm
    · have hij' : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
      have h' : 1 ≤ s+(j:ℝ) := by linarith
      rw [trip_end _ _ h']
      exact trip_sep hd (S.distinct (by omega) (by omega) (by omega))
        (S.distinct (by omega) (by omega) (by omega)) _
  rw [S.late i hs, S.late j hs, ite_eq_right (by omega : ¬i+1 = B)]
  split
  · exact (trip_sep hd (S.distinct (by omega) (by omega) (by omega))
      (S.distinct (by omega) (by omega) (by omega)) _).symm
  · exact stationary hd (S.distinct (by omega) (by omega) (by omega))

lemma motion_sep (hd : 0 < d) {i j : ℕ} (hi : i < B) (hj : j < B) (hne : i ≠ j)
    (s : ℝ) : Sep (S.motion i s) (S.motion j s) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact S.motion_sep_lt hd h hj s
  · exact (S.motion_sep_lt hd h hi s).symm

def Bounded (L J : ℕ) (v : Vec d) : Prop :=
  (∀ i, 0 ≤ v.1 i ∧ v.1 i ≤ L + (1/4 : ℝ)) ∧
  0 ≤ v.2 ∧ v.2 ≤ J + (1/4 : ℝ)

lemma trip_bound (i j : ℕ) (s : ℝ) : Bounded L J (trip (S.v i) (S.v j) s) :=
  ⟨fun l => leg_bounds (S.priv i l) (S.priv j l) 1 1 3 s (by norm_num),
    leg_bounds (S.shared i) (S.shared j) 2 0 2 s (by norm_num)⟩

lemma motion_bound (i : ℕ) (s : ℝ) : Bounded L J (S.motion i s) := by
  rcases le_total s 1 with hs | hs
  · rw [S.early i hs]
    exact S.trip_bound _ _ _
  rw [S.late i hs]
  split
  · exact S.trip_bound _ _ _
  · simpa only [trip_start _ _ (le_refl (0 : ℝ))] using S.trip_bound (i+1) i 0

end Sites
end HTRange.A.Phase
