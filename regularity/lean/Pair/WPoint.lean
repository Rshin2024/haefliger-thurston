import Pair.WPointBump

/-! Deterministic pointwise comparison of the Gram mean and its target. -/
noncomputable section
namespace HTPair.GridData
open HTPair.W HTPair.W.Point

variable {d : Shape} {n : ℕ} {r β a L C η K K' : ℝ} {x₀ : E d} {G : Grid d n}
    {Ω : Type} [Fintype Ω] {u : Fin n → Ω → Tone d}

private theorem one_bump (hG : GridData x₀ r β a L G) (x : E d) :
    ∃ q : Cell d n, (∀ q', q' ≠ q → G.bump q' x = 0) ∧ G.total x = G.bump q x := by
  by_cases h : ∃ q, G.bump q x ≠ 0
  · obtain ⟨q,hq⟩ := h
    have hmem := subset_tsupport (G.bump q) hq
    refine ⟨q,?_,hG.total_eq_of_mem q x hmem⟩
    intro q' hne
    by_contra hn
    exact Set.disjoint_left.mp (hG.sep hne) (subset_tsupport _ hn) hmem
  · push Not at h
    obtain ⟨q,hq⟩ := hG.total_is_bump x
    exact ⟨q,fun q' _ => h q', hq⟩

private theorem same_cell_mean (hu : ToneLaw n C η u)
    (i : Fin d.p) (g h : D d) (W V : Mask d) (x : E d)
    {q : Cell d n} (hq : ∀ q', q' ≠ q → G.bump q' (g x) = 0) :
    G.meanGram u i i g h W V x =
      avg (fun k : Fin n => G.amp^2 *
        (G.bump q (g x) * G.bump q (h x) * avg (fun b =>
          (u k b).eval i (g x) * (u k b).eval i (h x) *
            (W k.val x (u k b).q * V k.val x (u k b).q)))) := by
  rw [Grid.meanGram, Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · apply avg_congr
    intro k
    rw [← avg_scale, ← avg_scale]
    apply avg_congr
    intro b
    rw [Grid.pulse, Grid.pulse, hu.idx]
    ring
  · intro q' _ hne
    simp [Grid.pulse, hq q' hne, avg_zero]

private theorem cross_cell_zero (G : Grid d n) (u : Fin n → Ω → Tone d)
    {i j : Fin d.p} (hne : i ≠ j) (g h : D d) (W V : Mask d) (x : E d) :
    G.meanGram u i j g h W V x = 0 := by
  have he (q : Cell d n) (t : Tone d) :
      G.pulse q t i g W x * G.pulse q t j h V x = 0 := by
    by_cases hi : i = t.color
    · have hj : j ≠ t.color := fun hj => hne (hi.trans hj.symm)
      simp [Grid.pulse, Tone.eval, hj]
    · simp [Grid.pulse, Tone.eval, hi]
  simp only [Grid.meanGram, he, avg_zero, Finset.sum_const_zero]

/-- The masks may vary arbitrarily across bands. The product at a fixed
space point has precisely the frequency bounds required by the tone law. -/
theorem meanGram_point (hG : GridData x₀ r β a L G)
    (hu : ToneLaw n C η u) (hn : 0 < n) (hL : 1 ≤ L) (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (i j : Fin d.p) (g h : D d)
    (W V : Mask d) (x : E d)
    (hW : ∀ k q, |W k x q| ≤ K) (hV : ∀ k q, |V k x q| ≤ K')
    (hsize : K * K' ≤ C)
    (hlip : ∀ k q r, |W k x q * V k x q - W k x r * V k x r| ≤ C * dist q r)
    (hd : dist (g x) (h x) ≤ C) :
    |G.meanGram u i j g h W V x - G.pointTarget i j g h W V x| ≤
      a^2 * (η + K * K' * (L * (((n:ℝ)+1)/(wh n)^2))) := by
  by_cases hij : i = j
  · subst j
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let F (k : Fin n) (b : Freq d) := W k.val x b * V k.val x b
    have hF (k : Fin n) (b : Freq d) : |F k b| ≤ K * K' := by
      unfold F
      rw [abs_mul]
      exact mul_le_mul (hW _ _) (hV _ _) (abs_nonneg _) hK
    have law := hu.pair i (g x) (h x) hd F
      (fun k b => (hF k b).trans hsize) (fun k => hlip k.val)
    obtain ⟨q,hq,he⟩ := one_bump hG (g x)
    rw [same_cell_mean hu i g h W V x hq, Grid.pointTarget,
      ite_eq_left rfl, he, ← avg_scale, ← avg_sub]
    apply (abs_avg_le (fun k : Fin n => cell_loss hG hL q (g x) (h x) k.val
      (avg (fun b => (u k b).eval i (g x) * (u k b).eval i (h x) *
        F k (u k b).q)) (F k) (hF k))).trans
    rw [avg_scale, avg_add, avg_const]
    exact mul_le_mul_of_nonneg_left (add_le_add_left law _) (sq_nonneg _)
  · rw [cross_cell_zero G u hij, Grid.pointTarget, ite_eq_right hij, sub_zero, abs_zero]
    exact mul_nonneg (sq_nonneg _)
      (add_nonneg hη (mul_nonneg (mul_nonneg hK hK')
        (mul_nonneg (zero_le_one.trans hL) (by positivity))))

end HTPair.GridData
