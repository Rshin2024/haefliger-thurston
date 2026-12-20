import FirstOrder.SChange
import FirstOrder.SRoute

/-! Compare arbitrary reserved scales by routing at one common scale per slot. -/
noncomputable section
namespace HTFirst.S
open Filter FiniteOrderTools.Assembly

variable {n : ℕ} {I D : Type} {Q : I × D → ℝ} {δ : ℝ}

private theorem commonScale (C : Clock n I δ) (hQ : ∀ s, 1 ≤ Q s)
    (a : Address.Addresses D) (μ ν : I × D → ℝ)
    (U : Reserve Q δ (located C.e C.step (fun t => (a.old t : ℝ)) μ))
    (V : Reserve Q δ (located C.e C.step (fun t => (a.new t : ℝ)) ν)) :
    ∃ κ : I × D → ℝ, (∀ s, 0 < κ s) ∧ (∀ s, κ s ≤ μ s) ∧ (∀ s, κ s ≤ ν s) ∧
      (∀ s, κ s * Q s ≤ C.step s.1 * Address.clearance (a.old s.2) / 16) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ s in cofinite, κ s * Q s ≤ ε := by
  let b (s : I × D) := min (C.step s.1 * Address.clearance (a.old s.2) / 16) (U.ε s)
  let κ (s : I × D) := min (min (μ s) (ν s)) (b s / Q s)
  have hq (s) : 0 < Q s := zero_lt_one.trans_le (hQ s)
  have hb (s) : κ s * Q s ≤ b s :=
    (le_div_iff₀ (hq s)).mp (min_le_right _ _)
  refine ⟨κ, ?_, fun s => (min_le_left _ _).trans (min_le_left _ _),
    fun s => (min_le_left _ _).trans (min_le_right _ _),
    fun s => (hb s).trans (min_le_left _ _), ?_⟩
  · intro s
    have hp : 0 < μ s :=
      (mul_pos_iff_of_pos_left (radius_pos (C.step s.1) (a.old s.2))).mp (U.pos s)
    have hp' : 0 < ν s :=
      (mul_pos_iff_of_pos_left (radius_pos (C.step s.1) (a.new s.2))).mp (V.pos s)
    have hc := mul_pos (C.pos s.1) (Address.clearance_pos (a.old s.2))
    have bp : 0 < b s := lt_min (div_pos hc (by norm_num)) (U.tiny s).1
    exact lt_min (lt_min hp hp') (div_pos bp (hq s))
  · intro ε he
    exact (U.decay ε he).mono fun s h => (hb s).trans ((min_le_right _ _).trans h)

private theorem shrinkLocated (C : Clock n I δ) (hQ : ∀ s, 1 ≤ Q s)
    (q : D → ℝ) (μ κ : I × D → ℝ) (U : Reserve Q δ (located C.e C.step q μ))
    (hp : ∀ s, 0 < κ s) (hle : ∀ s, κ s ≤ μ s) :
    Link Q (located C.e C.step q μ) (located C.e C.step q κ) :=
  U.reduce hQ C (fun s => radius (C.step s.1) (q s.2) * κ s)
    (fun s => mul_pos (radius_pos _ _) (hp s))
    (fun s => mul_le_mul_of_nonneg_left (hle s) (radius_pos _ _).le)

/-- Reduce each endpoint to the common scale, route, and undo the final reduction. -/
theorem join (C : Clock n I δ) (hQ : ∀ s, 1 ≤ Q s) (a : Address.Addresses D)
    (μ ν : I × D → ℝ)
    (U : Reserve Q δ (located C.e C.step (fun t => (a.old t : ℝ)) μ))
    (V : Reserve Q δ (located C.e C.step (fun t => (a.new t : ℝ)) ν)) :
    Link Q (located C.e C.step (fun t => (a.old t : ℝ)) μ)
      (located C.e C.step (fun t => (a.new t : ℝ)) ν) := by
  obtain ⟨κ, hp, hm, hn, hb, hs⟩ := commonScale C hQ a μ ν U V
  have start := shrinkLocated C hQ _ μ κ U hp hm
  have finish := shrinkLocated C hQ _ ν κ V hp hn
  have middle := route hQ C.e C.he C.step C.pos C.le C.act a κ hp hb hs
  exact start.trans (middle.trans finish.symm)

end HTFirst.S
