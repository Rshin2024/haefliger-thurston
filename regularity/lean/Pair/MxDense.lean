import Pair.MxDenseCore
import Pair.MxFeatures
import Pair.WAnalytic

/-! # Approximation of continuous mark tests by bounded Lipschitz templates -/

noncomputable section
namespace HTPair.Mx
variable {d : Shape} {Y G : Type} [TopologicalSpace Y]

section Templates
variable {α : ∀ J : ℕ, (Fin J → G) → Y → Features d J}

/-- A scalar continuous test is uniformly approximable by a function
of finitely many features, globally bounded and Lipschitz on its input. -/
theorem exists_realizable [CompactSpace Y] (hc : FeatureCompat α)
    (hs : ∀ x y : Y, x ≠ y → ∃ W : C(Y, ℝ), Realizable α W ∧ W x ≠ W y)
    (f : C(Y, ℝ)) (ε : ℝ) (he : 0 < ε) :
    ∃ g : C(Y, ℝ), Realizable α g ∧ ‖g - f‖ < ε :=
  exists_observation_near (Realizable α) (realizable_const α)
    (fun h h' => h.add h' hc) (fun h h' => h.mul h' hc) hs f ε he

end Templates

variable {α : ∀ J : ℕ, (Fin J → G) → Y × Freq d → Features d J}
    [Group G] {N : ℕ → ℕ} {gr : ∀ m, Grid d (N m)}
    {marks : ℕ → ℕ → E d → Y} {a : G →* Maps d}

/-- A single finite template works at all stages. The controlling
constant absorbs the bounds of the finitely many selected actors. -/
theorem Realizable.forms {W : C(Y × Freq d, ℝ)} (hW : Realizable α W)
    (ha : ∀ g, uniformD (a g))
    (hread : ∀ J (f : Fin J → G) m k x q,
      α J f (marks m k x, q) = features (gr m) (fun i => a (f i) m) k x q) :
    ∃ C : ℝ, ∃ J : ℕ, 1 ≤ C ∧
      ∀ m, Form (gr m) C J (fun k x q => W (marks m k x, q)) := by
  obtain ⟨J,f,H,⟨B,hB,hH,hL⟩,he⟩ := hW
  choose c hc hctrl using fun i => ha (f i)
  let C := B + ∑ i, c i
  have h₀ (i) : 0 ≤ c i := zero_le_one.trans (hc i)
  have hBC : B ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h₀ i)
  have hC (i : Fin J) : c i ≤ C :=
    (Finset.single_le_sum (f := c) (fun j _ => h₀ j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (zero_le_one.trans hB))
  refine ⟨C,J,hB.trans hBC,fun m => ⟨fun i => a (f i) m,H,?_,?_,?_,?_⟩⟩
  · intro i
    exact ⟨(hctrl i m).1.mono (hC i) (hC i), (hctrl i m).2.mono (hC i) (hC i)⟩
  · exact fun z => (hH z).trans hBC
  · exact fun z z' => (hL z z').trans (mul_le_mul_of_nonneg_right hBC dist_nonneg)
  · intro k x q
    exact (he _).trans (congrArg H (hread J f m k x q))

/-- Uniform approximation on the mark and frequency product gives a common
error bound on every spatial ball and every empirical stage. -/
theorem approximable_marks [CompactSpace Y]
    (hc : FeatureCompat α) (hcont : ∀ J f, Continuous (α J f))
    (hsep : ∀ x y : Y × Freq d, x ≠ y → ∃ (J : ℕ) (f : Fin J → G), α J f x ≠ α J f y)
    (ha : ∀ g, uniformD (a g)) (hm : ∀ m k, Continuous (marks m k))
    (hread : ∀ J (f : Fin J → G) m k x q,
      α J f (marks m k x, q) = features (gr m) (fun i => a (f i) m) k x q)
    (W : C(Y × Freq d, ℝ)) :
    Approximable N gr (fun m k x q => W (marks m k x, q)) := by
  refine ⟨fun m k _ => W.continuous.comp (((hm m k).comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
  · refine ⟨max 1 ‖W‖,le_max_left ..,fun m k _ x q => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (W.norm_coe_le_norm _).trans (le_max_right ..)
  · intro R ε _ hε
    obtain ⟨V,hV,hnear⟩ := exists_realizable hc (feature_separates hcont hsep) W ε hε
    obtain ⟨C,J,hC,hf⟩ := hV.forms ha hread
    refine ⟨C,J,fun m k x q => V (marks m k x, q),hC,hf,fun m k _ x _ q => ?_⟩
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact ((V - W).norm_coe_le_norm (marks m k x, q)).trans hnear.le

end HTPair.Mx
