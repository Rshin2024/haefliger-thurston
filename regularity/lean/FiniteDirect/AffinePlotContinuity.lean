import FiniteDirect.AffinePlotEvaluate

/-!
# Uniform closeness of nearby slices in every fixed jet order

Apply compactness to the relative family F(t) F(s)⁻¹ on two parameter
copies and a common support ball. The spatial derivatives are iterated
at fixed parameters. They vary continuously in the joint variables.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff

variable {P E Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma spatial_continuous {u : P → E → Y} {z : P × E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry u) z) (k : ℕ) :
    ContinuousAt (fun w : P × E => ‖iteratedFDeriv ℝ k (u w.1) w.2‖) z := by
  induction k generalizing Y with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact h.continuousAt.norm
  | succ k ih =>
    simp_rw [← norm_iteratedFDeriv_fderiv]
    exact ih (u:=fun p => fderiv ℝ (u p)) (spatial_smooth h)

def ratio (F : P → Diff E) (p : P × P) := F p.1 * (F p.2)⁻¹

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] {S : Set P} {F : P → Diff E}

lemma Regular.ratio (h : Regular S F) : Regular (S ×ˢ S) (AffinePlot.ratio F) :=
  (h.precomp contDiff_fst (fun _ hp => hp.1)).mul
    (h.inverse.precomp contDiff_snd (fun _ hp => hp.2))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
lemma ratio_inside {t s : P} {r : ℝ}
    (ht : Inside (F t).val r) (hs : Inside (F s).val r) :
    Inside (ratio F (t,s)).val r := by
  have h := ht.mul hs.inv
  rw [max_self] at h
  exact h

lemma ratio_jet (hc : IsCompact S) (h : Regular S F) {r : ℝ}
    (hk : ∀ p ∈ S, Inside (F p).val r) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, ∀ s ∈ S, dist t s < δ →
      ∀ x, ‖iteratedFDeriv ℝ k (move (ratio F (t,s))) x‖ ≤ ε := by
  let u := fun p => move (ratio F p)
  let j := fun v : (P × P) × E => ‖iteratedFDeriv ℝ k (u v.1) v.2‖
  have hj : ContinuousOn j ((S ×ˢ S) ×ˢ closedBall (0:E) r) := by
    intro v hv
    have hu : ContDiffAt ℝ ∞ (Function.uncurry u) v :=
      (h.ratio.at_point hv.1).sub contDiffAt_snd
    exact (spatial_continuous hu k).continuousWithinAt
  have H := ((hc.prod hc).prod (isCompact_closedBall (0:E) r)).uniformContinuousOn_of_continuous hj
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp H ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht s hs hts x
  by_cases hx : x ∈ closedBall (0:E) r
  · have hdist : dist ((t,s),x) ((s,s),x) < δ := by
      simp only [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨⟨hts,hδ⟩,hδ⟩
    have hz : j ((s,s),x) = 0 := by
      change ‖iteratedFDeriv ℝ k (move (F s * (F s)⁻¹)) x‖ = 0
      rw [mul_inv_cancel]
      exact le_antisymm (Size.one k x k le_rfl) (norm_nonneg _)
    have hd := he ((t,s),x) ⟨⟨ht,hs⟩,hx⟩ ((s,s),x) ⟨⟨hs,hs⟩,hx⟩ hdist
    rw [hz,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ j ((t,s),x) from norm_nonneg _)]
      at hd
    exact hd.le
  · have hi := ratio_inside (F:=F) (hk t ht) (hk s hs)
    exact ((Fixes.off (n:=k) isClosed_closedBall (Inside.fixes (u:=ratio F (t,s)) hi) hx)
      k le_rfl).trans hε.le

theorem ratio_size (hc : IsCompact S) (h : Regular S F) {r : ℝ}
    (hk : ∀ p ∈ S, Inside (F p).val r) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, ∀ s ∈ S, dist t s < δ →
      Size (move (F t * (F s)⁻¹)) n ε := by
  choose d hd hi using fun k : Fin (n+1) => ratio_jet hc h hk k.val hε
  obtain ⟨i,_,hle⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨d i,hd i,?_⟩
  intro t ht s hs hts x k hk
  let l : Fin (n+1) := ⟨k,by omega⟩
  exact hi l t ht s hs (hts.trans_le (hle l (Finset.mem_univ _))) x

section Levels
variable {n : ℕ} {b m k : ℕ}

def AtLevel (b m k : ℕ) (σ : Plot E n) :=
  ∀ t s : Point n, dist t.val s.val ≤ (1/2:ℝ)^k →
    σ.val t * (σ.val s)⁻¹ ∈ (scale E).U b m ∧ gauge (σ.val t * (σ.val s)⁻¹) 1 ≤ 1/4

lemma AtLevel.mono {σ : Plot E n} (h : AtLevel b m k σ) {l : ℕ} (hk : k ≤ l) :
    AtLevel b m l σ :=
  fun t s ht => h t s (ht.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))

lemma reaches_level (σ : Plot E n) (h : ∀ t, Inside (σ.val t).val b) (m : ℕ) :
    ∃ k, AtLevel b m k σ := by
  obtain ⟨F,hF,he⟩ := σ.smooth
  have hk (p : Param n) (hp : p ∈ domain n) : Inside (F p).val b := by
    rw [he ⟨p,hp⟩]
    exact h _
  obtain ⟨δ,hδ,hsize⟩ := ratio_size (compact n) hF hk (max m 1)
    (lt_min (tol_pos m) (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨k,hk'⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨k,?_⟩
  intro t s hts
  have f := hsize t.val t.property s.val s.property (hts.trans_lt hk')
  have g := hsize s.val s.property t.val t.property
    (by rw [dist_comm]; exact hts.trans_lt hk')
  rw [he t,he s] at f g
  have hi := (h t).mul (h s).inv
  rw [max_self] at hi
  refine ⟨⟨hi,f.mono (le_max_left _ _) (min_le_left _ _),?_⟩,
    gauge_le (f.mono (le_max_right _ _) (min_le_right _ _))⟩
  rw [mul_inv_rev,inv_inv]
  exact g.mono (le_max_left _ _) (min_le_left _ _)

lemma point_dist (s t : Point n) : dist s.val t.val ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  have a := mem_Icc_of_mem_stdSimplex s.property i
  have b := mem_Icc_of_mem_stdSimplex t.property i
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

lemma AtLevel.all {σ : Plot E n} (h : AtLevel b m 0 σ) (t s : Point n) :
    σ.val t * (σ.val s)⁻¹ ∈ (scale E).U b m ∧ gauge (σ.val t * (σ.val s)⁻¹) 1 ≤ 1/4 :=
  h t s (by rw [pow_zero]; exact point_dist t s)

end Levels
end FiniteOrderTools.AffinePlot
