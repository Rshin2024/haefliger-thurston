import Peak.WMajorAlgebra
import Peak.WIntegrals
import Peak.CDet

/-! Integrated first-moment and quadratic bounds for the actual masked fields. -/
noncomputable section
namespace Peak
open MeasureTheory Filter

variable {d : Shape} {n : ℕ} {G : Grid d n} {z : Cell d n → Tone d}
  {x : E d} {r β a L C : ℝ} {g : D d}

private lemma probe_first_point (hG : GridData x r β a L G) (ha : 0 < a) (hg : ctrl C g)
    (hz : ∀ q, Valid n (z q)) (i : Fin d.p) (W : Weight d)
    (hw0 : ∀ k, k < n → ∀ y, 0 ≤ W k y) (y : E d) :
    ‖G.probe z i g W y‖ ≤ ∑ q, G.firstCell q (z q) g W y := by
  obtain ⟨q,hq⟩ := Major.active_cell hG (g y)
  rw [Major.probe_cell G z i g y hq W, Finset.sum_eq_single q]
  · have hw := hw0 _ (hz q).idx (g y)
    have hb : 0 ≤ G.amp * G.bump q (g y) * jac g y :=
      mul_nonneg (mul_nonneg (hG.amp.symm ▸ ha.le) (hG.nonneg q _)) (hg.det_pos y).le
    have he : |(z q).eval i (g y)| ≤ 1 := by
      unfold Tone.eval
      split
      · exact Real.abs_cos_le_one _
      · simp
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hw, Real.norm_eq_abs, Major.factor,
      abs_mul, abs_of_nonneg hb]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_of_le_one_right hb he) (norm_power_le _) (norm_nonneg _) hb) hw).trans
    unfold Grid.firstCell Major.direction
    exact le_of_eq (by ring)
  · intro j _ hj
    simp [Grid.firstCell, hq _ hj]
  · simp

/-- Absolute first moment for one mask and one actor. -/
theorem probe_first_le (hG : GridData x r β a L G) (ha : 0 < a) (hg : ctrl C g)
    (hz : ∀ q, Valid n (z q)) (i : Fin d.p) (W : Weight d)
    (hw : ∀ k, k < n → Continuous (W k)) (hw0 : ∀ k, k < n → ∀ y, 0 ≤ W k y) :
    (∫ y, ‖G.probe z i g W y‖) ≤ G.first z g W := by
  unfold Grid.first
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Eventually.of_forall (probe_first_point hG ha hg hz i W hw0))
  exact integrable_finsetSum Finset.univ (f := fun q => G.firstCell q (z q) g W)
    (fun q _ => hG.firstCell_integrable (hz q) hg hw q)

/-- A nonnegative family of masks of total weight at most one gives a
diagonal bound on the energy of every real linear combination. -/
theorem probe_quadratic_le (hG : GridData x r β a L G) (_ha : 0 < a) (hg : ctrl C g)
    (hz : ∀ q, Valid n (z q)) (i : Fin d.p) {ι : Type} [Fintype ι]
    (W : ι → Weight d) (hw : ∀ l k, k < n → Continuous (W l k))
    (hw0 : ∀ l k, k < n → ∀ y, 0 ≤ W l k y)
    (hs : ∀ k, k < n → ∀ y, (∑ l, W l k y) ≤ 1) (c : ι → ℝ) :
    (∫ y, dot (∑ l, c l • G.probe z i g (W l) y) (∑ l, c l • G.probe z i g (W l) y)) ≤
      ∑ l, c l ^ 2 * G.second z i g (W l) := by
  let F := fun (l : ι) (y : E d) => ∑ q, G.secondCell q (z q) i g (W l) y
  have hi (l : ι) : Integrable (F l) := by
    exact integrable_finsetSum Finset.univ (f := fun q => G.secondCell q (z q) i g (W l))
      (fun q _ => hG.secondCell_integrable (hz q) hg (hw l) q i)
  have ht (l : ι) : Integrable (fun y => c l ^ 2 * F l y) :=
    (hi l).const_mul (c l ^ 2)
  calc
    _ ≤ ∫ y, ∑ l, c l ^ 2 * F l y := by
      apply integral_mono_of_nonneg _
        (integrable_finsetSum Finset.univ (f := fun l y => c l ^ 2 * F l y) (fun l _ => ht l))
      · exact Eventually.of_forall (Major.quadratic hG hz i g W hw0 hs c)
      · apply Eventually.of_forall
        intro y
        exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    _ = _ := by
      rw [integral_finsetSum Finset.univ (f := fun l y => c l ^ 2 * F l y) (fun l _ => ht l)]
      exact Finset.sum_congr rfl fun l _ => integral_const_mul _ (F l)

end Peak
