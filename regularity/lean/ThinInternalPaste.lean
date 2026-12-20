import ThinInternalSteps

/-!
# Exact spatial identities for parallel copies

All identities are identities of spatial functions. Translations are
used only to define the copies. The compact step is constructed later.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Track
open Rapid Filter Real Set

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : Weight I}
  (T : Track a b D) {i : I} {s t : Finset ℕ} {j k : ℕ}
  {x y : Diff (D × P)} {z : D × P}

def strip (P : Type) [NormedAddCommGroup P] (i : I) : Set (D × P) :=
  {z | ‖z.1‖ ≤ T.spacing i/4}

lemma fits (u : arrays b D P) : ∀ᶠ i in cofinite, Fixes (T.strip P i) (u.val i) := by
  obtain ⟨w,h⟩ := arrays_iff.mp u.property
  obtain ⟨R,hr,hR⟩ := h.supports
  filter_upwards [T.narrow w hr] with i hi
  exact fixes_le (hR i) fun _ hz => (box_iff.mp hz).1.trans hi

omit [NormedSpace ℝ P] in
lemma unique_pos (hj : z - T.jump P i j ∈ T.strip P i)
    (hk : z - T.jump P i k ∈ T.strip P i) : j = k := by
  change ‖z.1 - (T.jump P i j).1‖ ≤ T.spacing i/4 at hj
  change ‖z.1 - (T.jump P i k).1‖ ≤ T.spacing i/4 at hk
  have he : ‖(T.jump P i j).1 - (T.jump P i k).1‖ < T.spacing i := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ z.1 _).trans_lt
    rw [norm_sub_rev _ z.1]
    linarith [T.distance_pos i]
  rcases lt_trichotomy j k with h|h|h
  · rw [norm_sub_rev] at he
    exact ((T.separated P i h).not_gt he).elim
  · exact h
  · exact ((T.separated P i h).not_gt he).elim

def wave (i : I) (s : Finset ℕ) (x : Diff (D × P)) (z : D × P) : D × P :=
  ∑ j ∈ s, move x (z - T.jump P i j)

def paste (i : I) (s : Finset ℕ) (x : Diff (D × P)) (z : D × P) : D × P :=
  z + T.wave i s x z

lemma paste_out (hx : Fixes (T.strip P i) x)
    (h : ∀ j ∈ s, z - T.jump P i j ∉ T.strip P i) : T.paste i s x z = z := by
  have h₀ : T.wave i s x z = 0 :=
    Finset.sum_eq_zero (fun j hj => sub_eq_zero.mpr (hx _ (h j hj)))
  rw [paste,h₀,add_zero]

lemma paste_at (hx : Fixes (T.strip P i) x) (hj : j ∈ s)
    (h : z - T.jump P i j ∈ T.strip P i) :
    T.paste i s x z = act x (z - T.jump P i j) + T.jump P i j := by
  rw [paste,wave,Finset.sum_eq_single_of_mem j hj,move_apply]
  · change z + (act x (z - _) - _) = _
    abel
  intro l _ hl
  exact sub_eq_zero.mpr (hx _ (fun he => hl (T.unique_pos he h)))

lemma paste_after (hx : Fixes (T.strip P i) x) (hy : Fixes (T.strip P i) y)
    (s : Finset ℕ) (z : D × P) :
    T.paste i s (x*y) z = T.paste i s x (T.paste i s y z) := by
  by_cases h : ∃ j ∈ s, z - T.jump P i j ∈ T.strip P i
  · obtain ⟨j,hj,h⟩ := h
    have he : T.paste i s y z - T.jump P i j = act y (z - T.jump P i j) := by
      rw [T.paste_at hy hj h,add_sub_cancel_right]
    rw [T.paste_at (hx.mul hy) hj h,T.paste_at hx hj (he.symm ▸ hy.mapsTo h),he,acts]
    rfl
  · push Not at h
    rw [T.paste_out (hx.mul hy) h,T.paste_out hy h,T.paste_out hx h]

lemma paste_split (hx : Fixes (T.strip P i) x) (hd : Disjoint s t) (z : D × P) :
    T.paste i (s ∪ t) x z = T.paste i s x (T.paste i t x z) := by
  by_cases h : ∃ j ∈ t, z - T.jump P i j ∈ T.strip P i
  · obtain ⟨j,hj,h⟩ := h
    have he : T.paste i t x z - T.jump P i j = act x (z - T.jump P i j) := by
      rw [T.paste_at hx hj h,add_sub_cancel_right]
    have hu (l : ℕ) (hl : l ∈ s) : T.paste i t x z - T.jump P i l ∉ T.strip P i := by
      intro hn
      have hjl := T.unique_pos hn (show T.paste i t x z - T.jump P i j ∈ T.strip P i by
        rw [he];exact hx.mapsTo h)
      exact Finset.disjoint_left.mp hd hl (hjl.symm ▸ hj)
    rw [T.paste_out hx hu,T.paste_at hx (Finset.mem_union_right s hj) h,T.paste_at hx hj h]
  · push Not at h
    rw [T.paste_out hx h,paste,paste,wave,Finset.sum_union hd]
    have he : T.wave i t x z = 0 :=
      Finset.sum_eq_zero (fun l hl => sub_eq_zero.mpr (hx _ (h l hl)))
    change z + (T.wave i s x z + T.wave i t x z) = _
    rw [he,add_zero]

lemma paste_step (i : I) (s : Finset ℕ) (x : Diff (D × P)) (z : D × P) :
    T.paste i (s.image Nat.succ) x (z + T.jump P i 1) = T.paste i s x z + T.jump P i 1 := by
  rw [paste,paste,wave,wave,Finset.sum_image Nat.succ_injective.injOn]
  rw [add_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.succ_eq_add_one,T.jump_succ P i j,add_sub_add_right_eq_sub]

lemma paste_singleton (i : I) (j : ℕ) (x : Diff (D × P)) (z : D × P) :
    T.paste i {j} x (z + T.jump P i j) = act x z + T.jump P i j := by
  rw [paste,wave,Finset.sum_singleton,add_sub_cancel_right,move_apply]
  change _ + (act x z - z) = _
  abel

end HaefligerThurston.ThinArray.Internal.Track
