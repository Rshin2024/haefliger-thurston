import Peak.PBlockDefs
import Peak.RMatrixCore

/-! The block of three observations has at most one active cell at each input. -/
noncomputable section
namespace Peak.P
open Filter Metric

variable {d : Shape} {n : ℕ}

private def cellPacket (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Weight d) (y : E d) (q : Cell d n) : Block d :=
  pkt G.amp (G.bump q (g y)) (W (z q).band (g y)) ((z q).eval i (g y))
    (fderiv ℝ (g : E d → E d) y) (z q).θ

private theorem block_sum (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Weight d) (y : E d) :
    block G z i g W y = ∑ q, cellPacket G z i g W y q := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    funext l
    rw [Finset.sum_apply]
    change G.probe z i g W y l = _
    rw [Grid.probe, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [cellPacket, pkt, ampT, jac]
    ring
  · rw [Prod.snd_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
      rfl

private theorem cellPacket_zero {G : Grid d n} (z : Cell d n → Tone d) (i : Fin d.p)
    {g : D d} (W : Weight d) {y : E d} {q : Cell d n} (hb : G.bump q (g y) = 0) :
    cellPacket G z i g W y q = 0 := by
  ext l <;> simp [cellPacket, pkt, hb]

private theorem block_active {G : Grid d n} {x : E d} {r β a L : ℝ}
    (hG : GridData x r β a L G) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Weight d) (y : E d) :
    ∃ q, block G z i g W y = cellPacket G z i g W y q ∧
      ∀ j, j ≠ q → cellPacket G z i g W y j = 0 := by
  have one : ∃ q, ∀ j, j ≠ q → G.bump j (g y) = 0 := by
    by_cases active : ∃ q, G.bump q (g y) ≠ 0
    · obtain ⟨q, hq⟩ := active
      refine ⟨q, fun j hne => ?_⟩
      by_contra hj
      exact Set.disjoint_left.mp (hG.sep hne) (subset_tsupport _ hj) (subset_tsupport _ hq)
    · push Not at active
      exact ⟨fun _ => 0, fun j _ => active j⟩
  obtain ⟨q, hq⟩ := one
  have zero (j) (hj : j ≠ q) : cellPacket G z i g W y j = 0 :=
    cellPacket_zero z i W (hq j hj)
  refine ⟨q, ?_, zero⟩
  rw [block_sum]
  exact Finset.sum_eq_single_of_mem q (Finset.mem_univ _) fun j _ hj => zero j hj

private theorem tone_abs (t : Tone d) (i : Fin d.p) (v : E d) :
    |t.eval i v| ≤ 1 := by
  unfold Tone.eval
  split
  · exact Real.abs_cos_le_one _
  · simp

/-- Disjointness transfers the one-packet bound without a factor counting cells. -/
theorem block_bound (d : Shape) (hp : PacketBounds d) : BlockBound d := by
  intro a C ha hC
  obtain ⟨K, hK, bound⟩ := (hp a C ha hC).1
  refine ⟨K, hK, ?_⟩
  intro n J G x r β L hG g W hg hW z hz i y
  obtain ⟨q, eq, _⟩ := block_active hG z i g W y
  rw [eq]
  constructor
  · unfold cellPacket
    rw [hG.amp]
    exact bound (hG.le q _) (form_abs hW _ _) (tone_abs _ _ _) (hg.matOK y) (hz q).unit
  · intro hy
    apply cellPacket_zero
    by_contra hb
    have hyx : dist (g y) x ≤ r := mem_closedBall.mp (hG.loc q (subset_tsupport _ hb))
    have hmove : dist y (g y) ≤ C := by
      rw [dist_comm, dist_eq_norm]
      exact (hg.1.size y).value
    have hdist := (dist_triangle y (g y) x).trans (add_le_add hmove hyx)
    have hnorm := dist_triangle y x 0
    rw [dist_zero_right, dist_zero_right] at hnorm
    unfold core at hy
    linarith

/-- At most two packet differences contribute, even if the active cell changes. -/
theorem block_close (d : Shape) (hp : PacketBounds d) (hi : InputClose d) : BlockClose d := by
  intro x r β a L C J ε hr hβ ha hL hC hε
  obtain ⟨η, hη, perturb⟩ := (hp a C ha hC).2 (ε/2) (half_pos hε)
  obtain ⟨δ, hδ, near⟩ := hi x r β a L C J η hr hβ ha hL hC hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [near] with n hn
  intro G hG g g' W W' hg hg' hW hW' hgg hww z hz i y hy
  have per_cell (q : Cell d n) :
      ‖cellPacket G z i g W y q - cellPacket G z i g' W' y q‖ ≤ ε/2 := by
    obtain ⟨hb, hw, hc, hA⟩ := hn hG hg hg' hW hW' hgg hww (hz q) q i y hy
    unfold cellPacket
    rw [hG.amp]
    exact perturb (hG.le q _) (form_abs hW _ _) (tone_abs _ _ _) (hg.matOK y) (hz q).unit
      (hG.le q _) (form_abs hW' _ _) (tone_abs _ _ _) (hg'.matOK y) hb hw hc hA
  obtain ⟨q, eq, hq⟩ := block_active hG z i g W y
  obtain ⟨q', eq', hq'⟩ := block_active hG z i g' W' y
  rw [eq, eq']
  by_cases e : q = q'
  · subst q'
    exact (per_cell q).trans (half_le_self hε.le)
  · have h₁ := per_cell q
    have h₂ := per_cell q'
    rw [hq' q e, sub_zero] at h₁
    rw [hq q' (Ne.symm e), zero_sub, norm_neg] at h₂
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (add_halves ε)))

end Peak.P
