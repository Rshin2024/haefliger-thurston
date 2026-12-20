import Peak.RMass
import Peak.RMatrix
import Peak.CDetBounds

/-! Uniform bounds on the masked cell probes. The fixed-frequency
Lipschitz estimate is used only for continuity. The norm and support
bounds are independent of this estimate and of the number of cells. -/
noncomputable section
namespace Peak
open Metric

variable {d : Shape} {n : ℕ} {x : E d} {r β a L : ℝ}

private theorem r_mass_sum {G : Grid d n} (hG : GridData x r β a L G)
    (y : E d) {C : ℝ} (hC : 0 ≤ C) (v : Cell d n → ℝ)
    (hz : ∀ j, G.bump j y = 0 → v j = 0) (hb : ∀ j, |v j| ≤ C) :
    |∑ j, v j| ≤ C := by
  by_cases h : ∃ i, G.bump i y ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hb i
    · intro j _ hj
      apply hz
      by_contra hn
      exact Set.disjoint_left.mp (hG.sep hj) (subset_tsupport _ hn) (subset_tsupport _ hi)
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero (fun j _ => hz j (h j)), abs_zero]
    exact hC

private theorem r_mass_power {K : ℝ} {y : E d} (hy : ‖y‖ ≤ K) (l : Ind d) :
    |power y l| ≤ K ^ d.d := by
  rw [power, Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin d.d, K := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro j _
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le y (l j)).trans hy
    _ = _ := by simp

private theorem r_mass_eval (t : Tone d) (i : Fin d.p) : Continuous (t.eval i) := by
  unfold Tone.eval
  by_cases h : i = t.color
  · simp only [h, ↓reduceIte]
    fun_prop
  · simp only [h, ↓reduceIte]
    exact continuous_const

private theorem r_mass_dist {Y : Type} [PseudoMetricSpace Y] {f : E d → Y} {C : ℝ}
    (h : ∀ y z, dist (f y) (f z) ≤ C * dist y z) : Continuous f := by
  apply LipschitzWith.continuous (K := ⟨|C|, abs_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro y z
  exact (h y z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)

variable {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
    {z : ∀ m, Cell d (N m) → Tone d} {W : ℕ → Weight d} {b : Maps d}

theorem r_slow_cont (hw : Slow N W) (m k : ℕ) (hk : k < N m) :
    Continuous (W m k) := by
  obtain ⟨η, _, hη⟩ := hw.lip
  apply r_mass_dist (C := η m * band (N m) k)
  intro y z
  rw [Real.dist_eq]
  exact hη m k hk y z

theorem r_probe_cont (hb : uniformD b) (hG : ∀ m, GridData x r β a L (G m))
    (hz : ∀ m j, Valid (N m) (z m j)) (hw : Slow N W) (i : Fin d.p) (m : ℕ) :
    Continuous ((G m).probe (z m) i (b m) (W m)) := by
  obtain ⟨K, _, hK⟩ := rR_bounds hb
  obtain ⟨_, _, hc⟩ := hb
  have hbc := (hc m).1.regular.continuous
  have hd : Continuous (jac (b m)) :=
    ContinuousLinearMap.continuous_det.comp ((hc m).1.regular.continuous_fderiv (by simp))
  apply continuous_pi
  intro l
  apply hd.mul
  apply continuous_finsetSum
  intro j _
  have ht := hz m j
  have hm := r_slow_cont hw m (z m j).band ht.idx
  have hp : Continuous (fun y => power (rR (b m) (z m j).θ y) l) := by
    have hv : Continuous (rR (b m) (z m j).θ) :=
      r_mass_dist (C := K) (fun y z' => (hK m _ ht.unit y z').2)
    apply continuous_finsetProd
    intro u _
    exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (l u)).comp hv
  exact ((((continuous_const.mul (((hG m).reg j).continuous.comp hbc)).mul
    (hm.comp hbc)).mul ((r_mass_eval (z m j) i).comp hbc)).mul hp)


theorem r_probe_good (hb : uniformD b) (hG : ∀ m, GridData x r β a L (G m))
    (hz : ∀ m j, Valid (N m) (z m j)) (hw : Slow N W) (i : Fin d.p) :
    good (fun m => (G m).probe (z m) i (b m) (W m)) := by
  refine ⟨r_probe_cont hb hG hz hw i, ?_⟩
  obtain ⟨K, hK, hR⟩ := rR_bounds hb
  obtain ⟨J, hJ, hdet, _⟩ := hb.lip_det
  obtain ⟨M, _, hg⟩ := hb
  let C := max (max 1 (J * (|a| * K ^ d.d))) (max M (r + ‖x‖))
  have hc : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hK0 := zero_le_one.trans hK
  have hJ0 := zero_le_one.trans hJ
  refine ⟨C, hc, ?_, ?_⟩
  · intro m y
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hc)).mpr
    intro l
    change ‖(G m).probe (z m) i (b m) (W m) y l‖ ≤ C
    rw [Real.norm_eq_abs, Grid.probe, abs_mul]
    refine le_trans ?_ ((le_max_right 1 (J * (|a| * K ^ d.d))).trans (le_max_left _ _))
    refine mul_le_mul (hdet m y) ?_ (abs_nonneg _) hJ0
    refine r_mass_sum (hG m) (b m y) (by positivity) _ ?_ ?_
    · intro j hj
      simp [hj]
    · intro j
      have he : |(z m j).eval i (b m y)| ≤ 1 := by
        unfold Tone.eval
        split
        · exact Real.abs_cos_le_one _
        · simp
      rw [abs_mul]
      refine mul_le_mul ?_ (r_mass_power (hR m _ (hz m j).unit y y).1 l)
        (abs_nonneg _) (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_mul, (hG m).amp]
      refine (mul_le_of_le_one_right (by positivity) he).trans ?_
      refine (mul_le_of_le_one_right (by positivity) (hw.bound m _ _)).trans ?_
      exact mul_le_of_le_one_right (abs_nonneg _) ((hG m).le j _)
  · intro m y hy
    have h0 (j : Cell d (N m)) : (G m).bump j (b m y) = 0 := by
      by_contra hn
      have hs := grid_comp_support (hg m) (hG m) j
        (show y ∈ tsupport (fun z => (G m).bump j (b m z)) from subset_tsupport _ hn)
      exact (not_le.mpr hy) ((mem_closedBall_zero_iff.mp hs).trans (le_max_right _ _))
    funext l
    simp [Grid.probe, h0]

end Peak
