import Peak.CSeparateCell

/-! # At most one cell contributes to a conditional Gram product -/

namespace Peak.Grid
open Function Metric

variable {d : Shape} {n : ℕ} {x₀ : E d} {r β a L : ℝ}
    {G : Grid d n} {Ω : Type} [Fintype Ω]

private theorem zero_cell (u : Fin n → Ω → Tone d) (q : Cell d n)
    (i j : Fin d.p) (g h : D d) (W V : Weight d) (x : E d)
    (hz : G.bump q (g x) = 0) :
    avg (fun k : Fin n => avg (fun b => dot (G.pulse q (u k b) i g W x)
      (G.pulse q (u k b) j h V x))) = 0 := by
  simp [avg, dot, pulse, hz]

theorem meanGram_zero (u : Fin n → Ω → Tone d) (i j : Fin d.p)
    (g h : D d) (W V : Weight d) (x : E d) (hz : ∀ q, G.bump q (g x) = 0) :
    G.meanGram u i j g h W V x = 0 :=
  Finset.sum_eq_zero fun q _ => zero_cell u q i j g h W V x (hz q)

theorem meanGram_off (hG : GridData x₀ r β a L G)
    (u : Fin n → Ω → Tone d) (i j : Fin d.p)
    (g h : D d) (W V : Weight d) (x : E d) (hx : g x ∉ closedBall x₀ r) :
    G.meanGram u i j g h W V x = 0 := by
  apply meanGram_zero
  intro q
  by_contra he
  exact hx (hG.loc q (subset_tsupport _ he))

/-- Disjoint cell supports remove any factor depending on the number of cells. -/
theorem meanGram_separated_le {C η : ℝ} {u : Fin n → Ω → Tone d}
    (hG : GridData x₀ r β a L G) (hu : ToneLaw n C η u) (hη : 0 ≤ η)
    (i j : Fin d.p) (g h : D d) (W V : Weight d) (x : E d)
    (hg : MatOK C (fderiv ℝ (g : E d → E d) x))
    (hh : MatOK C (fderiv ℝ (h : E d → E d) x))
    (hd : dist (g x) (h x) ≤ C)
    (hW : ∀ k, |W k (g x)| ≤ 1) (hV : ∀ k, |V k (h x)| ≤ 1)
    (hs : ∀ k : Fin n, band n k.val * dist (g x) (h x) < 1 →
      W k.val (g x) = 0 ∨ V k.val (h x) = 0) :
    |G.meanGram u i j g h W V x| ≤ a^2 * η := by
  by_cases e : ∀ q, G.bump q (g x) = 0
  · rw [meanGram_zero _ _ _ _ _ _ _ _ e, abs_zero]
    exact mul_nonneg (sq_nonneg _) hη
  push Not at e
  obtain ⟨q,hq⟩ := e
  rw [meanGram, Finset.sum_eq_single_of_mem q (Finset.mem_univ q), ← hG.amp]
  · exact mean_cell_le hu q i j g h W V x hg hh hd hW hV (hG.le q _) (hG.le q _) hs
  · intro p _ hp
    apply zero_cell
    by_contra he
    exact Set.disjoint_left.mp (hG.sep hp) (subset_tsupport _ he) (subset_tsupport _ hq)

end Peak.Grid
