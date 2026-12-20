import Orbit.WPointBump

/-! Deterministic pointwise comparison of the Gram mean and its target. -/
noncomputable section
namespace HTOrbit.GridData
open HTOrbit.W HTOrbit.W.Point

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
    (i : Fin d.p) (g h : D d) (W V : Weight d) (x : E d)
    {q : Cell d n} (hq : ∀ q', q' ≠ q → G.bump q' (g x) = 0) :
    G.meanGram u i i g h W V x =
      avg (fun k : Fin n => G.amp^2 * W k.val x * V k.val x *
        (G.bump q (g x) * G.bump q (h x) * pair u i (g x) (h x) k)) := by
  rw [Grid.meanGram, Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · apply avg_congr
    intro k
    rw [pair, ← avg_scale, ← avg_scale]
    apply avg_congr
    intro b
    rw [Grid.pulse, Grid.pulse, hu.idx]
    ring
  · intro q' _ hne
    simp [Grid.pulse, hq q' hne, avg_zero]

private theorem cross_cell_zero (G : Grid d n) (u : Fin n → Ω → Tone d)
    {i j : Fin d.p} (hne : i ≠ j) (g h : D d) (W V : Weight d) (x : E d) :
    G.meanGram u i j g h W V x = 0 := by
  have he (q : Cell d n) (t : Tone d) :
      G.pulse q t i g W x * G.pulse q t j h V x = 0 := by
    by_cases hi : i = t.color
    · have hj : j ≠ t.color := fun hj => hne (hi.trans hj.symm)
      simp [Grid.pulse, Tone.eval, hj]
    · simp [Grid.pulse, Tone.eval, hi]
  simp only [Grid.meanGram, he, avg_zero, Finset.sum_const_zero]

/-- The variation of a weight with the band need not satisfy any regularity
estimate here. Only the two pointwise bounds enter the error. -/
theorem meanGram_point [Nonempty Ω] (hG : GridData x₀ r β a L G)
    (hu : ToneLaw n C η u) (hn : 0 < n) (hL : 1 ≤ L) (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (i j : Fin d.p) (g h : D d)
    (W V : Weight d) (x : E d)
    (hW : ∀ k, k < n → |W k x| ≤ K) (hV : ∀ k, k < n → |V k x| ≤ K')
    (hd : dist (g x) (h x) ≤ C) :
    |G.meanGram u i j g h W V x - G.pointTarget i j g h W V x| ≤
      a^2 * K * K' * (η + avg (fun k : Fin n => bandLoss n k.val (dist (g x) (h x))) +
        L * (((n:ℝ)+1)/(wh n)^2)) := by
  have hA : 0 ≤ a^2 * K * K' := by positivity
  by_cases hij : i = j
  · subst j
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨q,hq,he⟩ := one_bump hG (g x)
    rw [same_cell_mean hu i g h W V x hq, Grid.pointTarget,
      ite_eq_left rfl, he, ← avg_scale, ← avg_sub]
    apply (abs_avg_le (fun k : Fin n => weight_loss hG hu hL hK hK' q i (g x) (h x)
      k (hW k.val k.isLt) (hV k.val k.isLt))).trans
    rw [avg_scale, avg_add, avg_add, avg_const]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left (noise_le hu i hd) _) _) hA
  · rw [cross_cell_zero G u hij, Grid.pointTarget, ite_eq_right hij, sub_zero, abs_zero]
    have hb := avg_nonneg (fun k : Fin n => bandLoss_nonneg n k.val
      (dist_nonneg : 0 ≤ dist (g x) (h x)))
    exact mul_nonneg hA (add_nonneg (add_nonneg hη hb)
      (mul_nonneg (zero_le_one.trans hL) (by positivity)))

end HTOrbit.GridData
