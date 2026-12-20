import FiniteCritical.OverlapMotion
import FiniteCritical.OverlapGrid
import FiniteCritical.Allocation

/-!
# The transferred partition has small weighted overlap at the true arguments

The smallness threshold depends on N. The final inequality has the same
constant θ as the assignment, with no loss in N or in the number of cubes.
-/

noncomputable section
namespace Critical.Overlap
open Set Metric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {N r M : ℕ} {L C ε D K θ : ℝ}
variable {g : Fin N → X ≃ X} {Q : Fin (N+1) → X ≃ X} {E O : Set X}

/-- The directly usable output of (14). -/
structure Weights (P : Grid I O r M K) (g : Fin N → X ≃ X)
    (p : I → Fin N → ℝ) (θ : ℝ) : Prop where
  nonneg : ∀ q i, 0 ≤ p q i
  unity : ∀ q, ∑ i, p q i = 1
  assigned : ∀ s : Finset I, ∀ x : X,
    ∑ q ∈ s, ∑ i, (g i '' P.big q).indicator (fun _ => p q i) x ≤ θ

theorem weights_of_dual [NeZero N] (P : Grid I O r M K)
    (h : Allocation.DualBound (fun q i => g i '' P.big q) θ) :
    ∃ p, Weights P g p θ := by
  obtain ⟨p, hp, hu, hs⟩ := Allocation.exists_assignment _ _ h
  exact ⟨p, hp, hu, hs⟩

/-- Conditions on the actual movement relative to R. -/
structure Safe (N r : ℕ) (L C ε D K : ℝ) : Prop where
  slow : ratio N r L C ε D ≤ 1
  half : 2 * L^2 * ratio N r L C ε D ≤ 1
  reach : 16 * L^2 * K * ratio N r L C ε D ≤ 1

def movementLimit (N r : ℕ) (L C D K : ℝ) :=
  1 / (1 + (1 + 2*L^2 + 16*L^2*K) * argumentCost N r L C * D^(r-1))

lemma movementLimit_pos (N r : ℕ) (hl : 0 < L) (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ K) :
    0 < movementLimit N r L C D K := by
  have h := argumentCost_nonneg (N := N) (r := r) hl hc
  unfold movementLimit
  positivity

lemma safe_of_small (hl : 0 < L) (hc : 0 ≤ C) (he : 0 ≤ ε) (hd : 0 ≤ D) (hk : 0 ≤ K)
    (hs : ε ≤ movementLimit N r L C D K) : Safe N r L C ε D K := by
  have h := argumentCost_nonneg (N := N) (r := r) hl hc
  have hr := ratio_nonneg (N := N) (r := r) hl hc he hd
  unfold movementLimit at hs
  rw [le_div_iff₀ (by positivity)] at hs
  have ha : ratio N r L C ε D + 2*L^2 * ratio N r L C ε D +
      16*L^2*K * ratio N r L C ε D ≤ 1 := by
    unfold ratio
    linarith only [hs, he]
  have h1 : 0 ≤ 2*L^2 * ratio N r L C ε D := by positivity
  have h2 : 0 ≤ 16*L^2*K * ratio N r L C ε D := by positivity
  exact ⟨by linarith only [ha,h1,h2], by linarith only [ha,hr,h2],
    by linarith only [ha,hr,h1]⟩

variable [NeZero N]

omit [NormedSpace ℝ X] in
/-- The depth at T_i stays large enough even if g_i⁻¹x is outside E. -/
lemma Control.at_argument (h : Control g Q E r L C ε)
    (hne : (enlarge g E)ᶜ.Nonempty) (hd : ∀ y, depth E y ≤ D)
    (hs : Safe N r L C ε D K) (x : X) (i : Fin N) :
    radius g E x ≤ 2*L^2 * depth (enlarge g E) (argument g Q i x) := by
  have hm := h.maps.radius_margin hne x i
  have ht := h.movement_ratio hd hs.slow x i
  let t := argument g Q i x
  let y := (g i).symm x
  have hb : depth (enlarge g E) y ≤
      depth (enlarge g E) t + ratio N r L C ε D * radius g E x := by
    apply (depth_step _ _ _).trans
    rw [dist_comm]
    exact add_le_add le_rfl ht
  have k := hm.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg L))
  have u := mul_le_mul_of_nonneg_right hs.half (radius_nonneg g E x)
  change radius g E x ≤ 2*L^2 * depth (enlarge g E) t
  linarith only [k,u]

/-- If a small cube contributes at T_i, its double contributes at y_i. -/
theorem Control.reach (h : Control g Q E r L C ε)
    (P : Grid I (enlarge g E) r M K)
    (hne : (enlarge g E)ᶜ.Nonempty) (hd : ∀ y, depth E y ≤ D)
    (hs : Safe N r L C ε D K) {x : X} {i : Fin N} {q : I}
    (hq : argument g Q i x ∈ P.small q) : x ∈ g i '' P.big q := by
  have hD := (depth_nonneg E x).trans (hd x)
  have hr := ratio_nonneg (N := N) (r := r) h.maps.pos h.coeff h.size hD
  have hR := (h.at_argument hne hd hs x i).trans
    (mul_le_mul_of_nonneg_left (P.depth_le q _ hq) (by positivity))
  have ha := (h.movement_ratio hd hs.slow x i).trans (mul_le_mul_of_nonneg_left hR hr)
  have hb := mul_le_mul_of_nonneg_right hs.reach (P.positive q).le
  refine ⟨(g i).symm x, P.room _ _ _ hq ?_, Equiv.apply_symm_apply ..⟩
  linarith only [ha,hb,P.positive q]

variable {P : Grid I (enlarge g E) r M K} {p : I → Fin N → ℝ}

/-- From the assignment on fixed doubled cubes to the weighted total
on the shifted active sets. This theorem does not assume I is finite. -/
theorem Control.weighted (h : Control g Q E r L C ε) (w : Weights P g p θ)
    (hne : (enlarge g E)ᶜ.Nonempty) (hd : ∀ y, depth E y ≤ D)
    (hs : Safe N r L C ε D K) (x : X) :
    ∑ i, ∑ q ∈ P.active (argument g Q i x), p q i ≤ θ := by
  classical
  let A (i : Fin N) := P.active (argument g Q i x)
  let s := Finset.univ.biUnion A
  apply le_trans _ (w.assigned s x)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  have hsub : A i ⊆ s := Finset.subset_biUnion_of_mem A hi
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · exact le_of_eq (Finset.sum_congr rfl (fun q hq =>
      (Set.indicator_of_mem (h.reach P hne hd hs ((P.membership _ _).mp hq))
        (fun _ => p q i)).symm))
  · intro q _ _
    simp only [Set.indicator_apply]
    split
    · exact w.nonneg q i
    · exact le_rfl

end Critical.Overlap

