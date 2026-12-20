import Peak.WSecondJac
import Peak.WObs
import Peak.WGridInterface
import Peak.SMoments
import Peak.RMatrixCore
import Peak.WAvgs

/-! Conditional second moments on one active grid cell, before integration. -/
noncomputable section
namespace Peak
namespace SecondPoint

variable {d : Shape} {n : ℕ} {C η t a r β L : ℝ} {G : Grid d n} {g : D d}
  {Ω : Type} [Fintype Ω] {u : Fin n → Ω → Tone d} {x : E d} {W : Weight d}

/-- The polar error is absorbed using the fixed positive determinant bin. -/
private theorem cost (d : Shape) {J t a η : ℝ} (hJ : 0 < J) (ha : 0 < a)
    (ht : t ^ d.p ≤ J⁻¹) (he : η ≤ 10 * t ^ d.p / a) :
    J ^ 2 * ((2*(d.p:ℝ))⁻¹ * (t ^ d.p + J⁻¹) + η) ≤
      ((20*d.p:ℝ)/a + 2) * (J / (2*(d.p:ℝ))) := by
  have hp : 0 < (d.p : ℝ) := Nat.cast_pos.mpr (by have := d.hp; omega)
  have he' : η ≤ 10 * J⁻¹ / a :=
    he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) ha.le)
  calc
    _ ≤ J ^ 2 * ((2*(d.p:ℝ))⁻¹ * (J⁻¹ + J⁻¹) + 10 * J⁻¹ / a) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add_left ht _) (by positivity)) he') (sq_nonneg _)
    _ = _ := by field_simp; ring

private theorem cell (hu : ToneLaw n C η u) (hg : ctrl C g)
    (ha : 0 < a) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : η ≤ 10 * t ^ d.p / a)
    (q : Cell d n) (k : Fin n) (i : Fin d.p) (y : E d)
    (hw : 0 ≤ W k.val (g y)) (hs : W k.val (g y) ≠ 0 → t ^ d.p ≤ (jac g y)⁻¹) :
    t^(d.p-2) * avg (fun b => G.secondCell q (u k b) i g W y) ≤
      ((20*d.p:ℝ)/a + 2) * (jac g y *
        (G.amp^2 * (G.bump q (g y))^2 * W k.val (g y) / (2*(d.p:ℝ)))) := by
  by_cases hz : W k.val (g y) = 0
  · simp [Grid.secondCell, hu.idx, hz, avg]
  let A := fderiv ℝ (g : E d → E d) y
  let M := (G.amp * G.bump q (g y))^2 * W k.val (g y)
  let F := fun b => ((u k b).eval i (g y))^2 *
    ‖dual (trans A (u k b).θ)‖ ^ (2*d.d)
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) hw
  have hF : t^(d.p-2) * avg F ≤ (2*(d.p:ℝ))⁻¹ * (t ^ d.p + (jac g y)⁻¹) + η :=
    hu.second k i (g y) (hg.matOK y) ht ht'
  have hcell (b : Ω) :
      G.secondCell q (u k b) i g W y = M * (jac g y)^2 * F b := by
    rw [Grid.secondCell, hu.idx]
    unfold M F A
    ring
  calc
    _ = M * ((jac g y)^2 * (t^(d.p-2) * avg F)) := by
      simp_rw [hcell]
      rw [Peak.W.avg_scale]
      ring
    _ ≤ M * (((20*d.p:ℝ)/a + 2) * (jac g y / (2*(d.p:ℝ)))) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hF (sq_nonneg _)).trans
        (cost d (hg.det_pos y) ha (hs hz) he)) hM
    _ = _ := by unfold M; ring

lemma active (hG : GridData x r β a L G) (y : E d) :
    ∃ q : Cell d n, (∀ j, j ≠ q → G.bump j y = 0) ∧ G.total y = G.bump q y := by
  have hex : ∃ q : Cell d n, ∀ j, j ≠ q → G.bump j y = 0 := by
    by_cases h : ∃ i, G.bump i y ≠ 0
    · obtain ⟨i,hi⟩ := h
      refine ⟨i, ?_⟩
      intro j hj
      by_contra hn
      exact Set.disjoint_left.mp (hG.sep hj) (subset_tsupport _ hn) (subset_tsupport _ hi)
    · push Not at h
      exact ⟨fun _ => ⟨0, by positivity⟩, fun j _ => h j⟩
  obtain ⟨q,hq⟩ := hex
  refine ⟨q, hq, ?_⟩
  rw [Grid.total, Finset.sum_eq_single q]
  · exact fun j _ hne => hq j hne
  · simp

/-- Both sides read the same single cell at the inverse image. The Jacobian
remaining after the angular estimate is the change-of-variables factor. -/
theorem point (hG : GridData x r β a L G) (hu : ToneLaw n C η u) (hg : ctrl C g)
    (ha : 0 < a) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : η ≤ 10 * t ^ d.p / a)
    (i : Fin d.p) (y : E d)
    (hw : ∀ k, 0 ≤ W k (g y)) (hs : ∀ k, W k (g y) ≠ 0 → t ^ d.p ≤ (jac g y)⁻¹) :
    t^(d.p-2) * G.meanSecond u i g W y ≤
      ((20*d.p:ℝ)/a + 2) * (jac g y * avg (fun k : Fin n =>
        G.amp^2 * (G.total (g y))^2 * W k.val (g y) / (2*(d.p:ℝ)))) := by
  obtain ⟨q,hq,htot⟩ := active hG (g y)
  have heq : G.meanSecond u i g W y =
      avg (fun k => avg (fun b => G.secondCell q (u k b) i g W y)) := by
    rw [Grid.meanSecond, Finset.sum_eq_single q]
    · intro q' _ hne
      simp [Grid.secondCell, hq q' hne, avg]
    · simp
  rw [heq, htot, ← Peak.W.avg_scale, ← Peak.W.avg_scale, ← Peak.W.avg_scale]
  exact Peak.W.avg_mono fun k => cell (G := G) (W := W) hu hg ha ht ht' he q k i y
    (hw k.val) (hs k.val)

end SecondPoint
end Peak
