import Pair.SBase
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Family.SRound

/-! Uniform finite quadrature for bounded Lipschitz tests on the frequency window. -/
noncomputable section
namespace HTPair.S
open Set MeasureTheory Metric
open scoped Function

/-- Disjointize a finite cover by balls of radius R. The center of an original
ball need not remain in its assigned measurable cell. -/
private theorem quadCover (d : Shape) {R : ℝ} (hR : 0 < R) :
    ∃ (n : ℕ) (x : Fin n → Freq d) (V : Fin n → Set (Freq d)),
      (∀ i, MeasurableSet (V i)) ∧ Pairwise (Disjoint on V) ∧
      (⋃ i, V i) = univ ∧ ∀ i, ∀ y ∈ V i, dist (x i) y < R := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Freq d => ball x R) (fun _ => isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y, mem_ball_self hR⟩)
  let n := Fintype.card ↥s
  let e : ↥s ≃ Fin n := Fintype.equivFin ↥s
  let x : Fin n → Freq d := fun i => (e.symm i).val
  let V : Fin n → Set (Freq d) := fun i => ball (x i) R
  refine ⟨n, x, disjointed V, ?_, disjoint_disjointed V, ?_, ?_⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact measurableSet_ball.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (show MeasurableSet (V j) from measurableSet_ball).compl)
  · rw [iUnion_disjointed]
    apply eq_univ_of_forall
    intro y
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨hzs, hyz⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨e ⟨z, hzs⟩, ?_⟩
    simpa only [V, x, Equiv.symm_apply_apply] using hyz
  · intro i y hy
    rw [dist_comm]
    exact mem_ball.mp (disjointed_subset V i hy)

/-- The integration error is bounded by the common oscillation on the cells. -/
private theorem quadApprox {d : Shape} {n : ℕ} (x : Fin n → Freq d)
    (V : Fin n → Set (Freq d)) (hm : ∀ i, MeasurableSet (V i))
    (hd : Pairwise (Disjoint on V)) (hu : (⋃ i, V i) = univ)
    {F : Freq d → ℝ} (hf : Continuous F) {ε : ℝ}
    (h : ∀ i, ∀ y ∈ V i, |F (x i) - F y| ≤ ε) :
    |(∑ i, (law d).real (V i) * F (x i)) - ∫ q, F q ∂law d| ≤ ε := by
  have hi : Integrable F (law d) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : (∫ y, F y ∂law d) = ∑ i, ∫ y in V i, F y ∂law d := by
    have h' := integral_iUnion_fintype hm hd (μ := law d) (f := F) (fun _ => hi.integrableOn)
    rwa [hu, setIntegral_univ] at h'
  have hcell (i : Fin n) :
      |(law d).real (V i) * F (x i) - ∫ y in V i, F y ∂law d| ≤ ε * (law d).real (V i) := by
    have h' := norm_setIntegral_le_of_norm_le_const
      (f := fun y => F (x i) - F y) (measure_lt_top (law d) (V i))
      (C := ε) (fun y hy => by rw [Real.norm_eq_abs]; exact h i y hy)
    rw [integral_sub (integrable_const _) hi.integrableOn, setIntegral_const,
      smul_eq_mul, Real.norm_eq_abs] at h'
    exact h'
  rw [hI, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| calc
    _ ≤ ∑ i, ε * (law d).real (V i) := Finset.sum_le_sum fun i _ => hcell i
    _ = ε := by
      rw [← Finset.mul_sum, ← measureReal_iUnion_fintype hd hm, hu, probReal_univ, mul_one]

/-- A single uniform finite sample integrates all the bounded Lipschitz tests. -/
theorem quad (d : Shape) {C η : ℝ} (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (x : α → Freq d),
      ∀ F : Freq d → ℝ, Test C F →
        |avg (fun i => F (x i)) - ∫ q, F q ∂law d| ≤ η := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hr : 0 < η / 2 / C := div_pos (half_pos hη) hc
  obtain ⟨n, x, V, hm, hd, hu, hdist⟩ := quadCover d (half_pos hr)
  let w := fun i => (law d).real (V i)
  have hsum : ∑ i, w i = 1 := by
    unfold w
    rw [← measureReal_iUnion_fintype hd hm, hu, probReal_univ]
  have hn : Nonempty (Fin n) := by
    by_contra h
    have : IsEmpty (Fin n) := not_nonempty_iff.mp h
    simp at hsum
  obtain ⟨α, hα, hα', y, hy⟩ :=
    HTFamily.sRound w (fun _ => measureReal_nonneg) hsum hc (half_pos hη)
  refine ⟨α, hα, hα', fun i => x (y i), ?_⟩
  intro F hF
  have h₁ : |avg (fun i => F (x (y i))) - ∑ j, w j * F (x j)| ≤ η / 2 :=
    hy (fun i => F (x i)) (fun i => hF.1 (x i))
  have hosc (i : Fin n) (z : Freq d) (hz : z ∈ V i) : |F (x i) - F z| ≤ η / 2 := by
    refine (hF.2 (x i) z).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp ((hdist i z hz).trans (half_lt_self hr)).le
  have hl : LipschitzWith C.toNNReal F := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    rw [Real.dist_eq, Real.coe_toNNReal C hc.le]
    exact hF.2 q r
  have h₂ := quadApprox x V hm hd hu hl.continuous hosc
  exact (abs_sub_le _ (∑ j, w j * F (x j)) _).trans
    ((add_le_add h₁ h₂).trans (add_halves η).le)

end HTPair.S
