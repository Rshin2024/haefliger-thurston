import Range.APhaseClock

/-! Normalization of the spare-site motion gives the one-digit path. -/
noncomputable section
namespace HTRange.A
namespace Phase

variable {d B L J N : ℕ}

def scale (L J : ℕ) (u : Vec d) : Vec d :=
  (fun l => u.1 l / (L:ℝ), u.2 / (J:ℝ))

private lemma normalized_bound (hN : 2 ≤ N) {x : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (N:ℝ)+1/4) : 0 ≤ x / (N:ℝ) ∧ x / (N:ℝ) ≤ 2 := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  exact ⟨div_nonneg hx.1 hp.le, (div_le_iff₀ hp).mpr (by linarith [hx.2])⟩

private lemma normalized_gap (hN : 2 ≤ N) {x y : ℝ} (h : 1/4 ≤ |x-y|) :
    1/(4*N:ℝ) ≤ |x/N-y/N| := by
  have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [← sub_div, abs_div, abs_of_pos hp, ← div_div]
  exact div_le_div_of_nonneg_right h hp.le

private lemma normalized_lip (hN : 2 ≤ N) {x y D : ℝ} (hD : 0 ≤ D)
    (h : |x-y| ≤ (4*(N:ℝ)+2)*(2*D)) : |x/N-y/N| ≤ 10 * D := by
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_right h2 hD]

lemma path_from_sites (S : Sites d B L J) (hd : 0 < d) (hb : 0 < B)
    (hL : 2 ≤ L) (hJ : 2 ≤ J) : Nonempty (Path d B L J) := by
  refine ⟨⟨fun i t => scale L J (S.motion (i%B) (clock B t)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Nat.zero_mod, S.begin_at hb (by norm_num : (0:ℝ) ≤ 1/4), S.start]
    ext <;> simp [scale, point]
  · intro i t h
    rw [S.begin_at (Nat.mod_lt i hb) h, S.begin_at (Nat.mod_lt i hb) (by norm_num : (0:ℝ) ≤ 1/4)]
  · intro i t h
    rw [S.finish_at (Nat.mod_lt i hb) h, S.finish_at (Nat.mod_lt i hb) (by norm_num : (3:ℝ)/4 ≤ 1)]
  · intro i hi
    rw [Nat.mod_eq_of_lt hi, Nat.mod_mod, S.finish_at hi (by norm_num : (3:ℝ)/4 ≤ 1),
        S.begin_at (Nat.mod_lt (i+1) hb) (by norm_num : (0:ℝ) ≤ 1/4)]
  · intro i t
    have h := S.motion_bound (i%B) (clock B t)
    exact ⟨fun l => normalized_bound hL (h.1 l), normalized_bound hJ h.2⟩
  · intro i j hi hj hne t
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
    rcases S.motion_sep hd hi hj hne (clock B t) with ⟨l,h⟩ | h
    · exact Or.inl ⟨l, normalized_gap hL h⟩
    · exact Or.inr (normalized_gap hJ h)
  · refine ⟨10 * (2*((B:ℝ)+1)), by positivity, ?_⟩
    intro i s t
    have h := S.motion_lip (i%B) (clock B s) (clock B t)
    rw [clock_dist] at h
    have hp : 0 ≤ 2*((B:ℝ)+1) * |s-t| := by positivity
    rw [mul_assoc 10]
    exact ⟨fun l => normalized_lip hL hp (h.1 l), normalized_lip hJ hp h.2⟩

end Phase

theorem path_exists {d B L J : ℕ} (hd : 0 < d) (hL : 2 ≤ L) (hJ : 2 ≤ J)
    (hB : B = L^d * J) : Nonempty (Path d B L J) := by
  obtain ⟨S⟩ := Phase.sites_exist hL hJ hB
  have hb : 0 < B := by rw [hB]; positivity
  exact Phase.path_from_sites S hd hb hL hJ

end HTRange.A
