import Ortho.Decision

/-! The exact finite-order cutoff, cardinality, integral and rational ranks. -/

noncomputable section
namespace RegularityProfile.Ortho
open Cardinal
open scoped Topology TensorProduct

theorem exact_first (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : BOFiber r h n) :
    (∀ i : ℕ, i < n + max 2 ((n-1)/(r-1)+1) → Subsingleton (π_ i (BOFiber r h n) x)) ∧
    Nontrivial (π_ (n + max 2 ((n-1)/(r-1)+1)) (BOFiber r h n) x) ∧
    #(π_ (n + max 2 ((n-1)/(r-1)+1)) (BOFiber r h n) x) = 2 ^ ℵ₀ := by
  let e := toLinearPi n r h x
  obtain ⟨lo,hi,card⟩ :=
    RegularityProfile.exact_first n r hn hr h ((atOrder n r h).symm x)
  refine ⟨fun i lt => (e i).subsingleton_congr.mpr (lo i lt), ?_,
    (Cardinal.mk_congr (e _)).trans card⟩
  rw [← not_subsingleton_iff_nontrivial, (e _).subsingleton_congr]
  exact not_subsingleton_iff_nontrivial.mpr hi

theorem exact_rank (n r k : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1))
    (h : 1 ≤ (r : ℕ∞)) (x : BOFiber r h n) [Nontrivial (Fin k)] :
    Module.rank ℤ (Additive (π_ k (BOFiber r h n) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (BOFiber r h n) x)) = 2 ^ ℵ₀ ∧
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ k (BOFiber r h n) x),
      Function.Injective L := by
  have h₂ : 2 ≤ k := hk.symm ▸ ((le_max_left _ _).trans (Nat.le_add_left _ n))
  obtain _ | _ | m := k
  · omega
  · omega
  let u : Additive (π_ (m+2) (BOFiber r h n) x) ≃ₗ[ℤ]
      Additive (π_ (m+2) (Fiber r h n) ((atOrder n r h).symm x)) :=
    (piAddEquiv (atOrder n r h).symm x m).toIntLinearEquiv
  obtain ⟨rk,_,L,hL⟩ := RegularityProfile.exact_rank n r (m+2) hn hr hk h
    ((atOrder n r h).symm x)
  have eq := u.rank_eq.trans rk
  exact ⟨eq,(rationalize m x).trans eq,u.symm.toLinearMap.comp L,u.symm.injective.comp hL⟩

theorem first_possible (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : BOFiber r h n) :
    Nontrivial (π_ (n+2) (BOFiber r h n) x) ↔ n ≤ 2*(r-1) := by
  rw [← not_subsingleton_iff_nontrivial, (toLinearPi n r h x _).subsingleton_congr,
    not_subsingleton_iff_nontrivial]
  exact RegularityProfile.first_possible n r hn hr h _

theorem exact_through (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : BOFiber r h n) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (BOFiber r h n) x)) ↔
      N < n + max 2 ((n-1)/(r-1)+1) :=
  (through_iff n r h x N).trans (RegularityProfile.exact_through n r N hn hr h _)

end RegularityProfile.Ortho
