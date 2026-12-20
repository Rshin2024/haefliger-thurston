import Bare.Answer

/-! # Exact positive-degree vanishing with the consecutive-arrow definitions -/
noncomputable section
namespace StandardGerms
open Cardinal
open scoped Topology TensorProduct

theorem exact_first (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) (x : Fiber D) :
    (∀ i : ℕ, i < n + max 2 ((n-1)/(r-1)+1) → Subsingleton (π_ i (Fiber D) x)) ∧
      Nontrivial (π_ (n + max 2 ((n-1)/(r-1)+1)) (Fiber D) x) ∧
      #(π_ (n + max 2 ((n-1)/(r-1)+1)) (Fiber D) x) = 2 ^ ℵ₀ := by
  have hr' : 1 ≤ (r : ℕ∞) := by exact_mod_cast (show 1 ≤ r by omega)
  let e := comparison n r hr' D h
  let q := PlainHaefliger.onHomotopy e x
  obtain ⟨lo,nonzero,rank⟩ := RegularityProfile.exact_first n r hn hr hr' (e x)
  refine ⟨fun i hi => (q i).subsingleton_congr.mpr (lo i hi), ?_,
    (Cardinal.mk_congr (q _)).trans rank⟩
  rw [← not_subsingleton_iff_nontrivial, (q _).subsingleton_congr]
  exact not_subsingleton_iff_nontrivial.mpr nonzero

theorem exact_rank (n r k : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1))
    (D : C(BGerms r n,BGL n)) (h : Derivative D) (x : Fiber D)
    [Nontrivial (Fin k)] :
    Module.rank ℤ (Additive (π_ k (Fiber D) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (Fiber D) x)) = 2 ^ ℵ₀ := by
  have hr' : 1 ≤ (r : ℕ∞) := by exact_mod_cast (show 1 ≤ r by omega)
  have hk' : 2 ≤ k := by omega
  obtain _|_|m := k
  · omega
  · omega
  let e := comparison n r hr' D h
  have a := (RegularityProfile.transfer_rank m e x).trans
    (RegularityProfile.exact_rank n r (m+2) hn hr hk hr' (e x)).1
  exact ⟨a,(RegularityProfile.rationalize m x).trans a⟩

theorem round (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) :
    (∀ i : ℕ, i ≤ N →
      ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1), Fiber D),
        ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1), Fiber D),
          ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
      N < n + max 2 ((n-1)/(r-1)+1) := by
  have hr' : 1 ≤ (r : ℕ∞) := by exact_mod_cast (show 1 ≤ r by omega)
  let e := comparison n r hr' D h
  refine Iff.trans ?_ (RegularityProfile.exact_extensions_at n r N hn hr hr')
  exact ⟨RegularityProfile.carry_fill e.symm,RegularityProfile.carry_fill e⟩

#print axioms exact_first
#print axioms exact_rank
#print axioms round

end StandardGerms
