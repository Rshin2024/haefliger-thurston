import Pair.GMerge

/-! # Locating the first nonzero homotopy degree -/
noncomputable section
namespace HTPair
open scoped Topology

theorem firstDegree_lower (n r : ℕ) : n+2 ≤ firstDegree n r :=
  Nat.add_le_add_left (le_max_left _ _) n

/-- The two-color range includes the equality case supplied by the higher family. -/
theorem firstDegree_eq_add_two (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    firstDegree n r = n+2 ↔ n ≤ 2*(r-1) := by
  have low : 2 ≤ firstPlotDegree n r := le_max_left _ _
  have h := firstPlotDegree_le n r 2 hr (by omega)
  unfold firstDegree
  omega

/-- A first failure precisely at twice the dimension occurs in the
plane or at differentiability two. -/
theorem firstDegree_eq_twice (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) :
    firstDegree n r = 2*n ↔ n = 2 ∨ r = 2 := by
  constructor
  · intro he
    by_contra! h
    have h₁ : n ≤ (n-1)*(r-1) :=
      (show n ≤ (n-1)*2 by omega).trans
        (Nat.mul_le_mul_left _ (by omega))
    have h₂ := (firstPlotDegree_le n r (n-1) hr (by omega)).mpr ⟨by omega,h₁⟩
    unfold firstDegree at he
    omega
  · rintro (rfl|rfl)
    · have := firstDegree_lower 2 r
      have := firstDegree_le 2 r hr hn
      omega
    · simp only [firstDegree,firstPlotDegree,show 2-1=1 by decide,Nat.div_one]
      omega

theorem firstDegree_antitone (n r s : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r) (hs : r ≤ s) :
    firstDegree n s ≤ firstDegree n r := by
  apply Nat.add_le_add_left
  have e := (firstPlotDegree_le n r _ hr (by omega)).mp le_rfl
  exact (firstPlotDegree_le n s _ (by omega) (by omega)).mpr
    ⟨e.1,e.2.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem G.add_two_of (h : G.Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (x : G.Fiber n r) :
    Nontrivial (π_ (n+2) (G.Fiber n r) x) ↔ n ≤ 2*(r-1) := by
  rw [← firstDegree_eq_add_two n r hr hn]
  have e := (G.combined h n r hr hn).first x
  constructor
  · intro nt
    exact (firstDegree_lower n r).eq_or_lt.elim Eq.symm
      (fun lt => False.elim (not_subsingleton_iff_nontrivial.mpr nt (e.1 _ lt)))
  · intro he
    exact he ▸ e.2.1

end HTPair
