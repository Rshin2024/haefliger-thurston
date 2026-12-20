import Orbit.GTransportCard
import Disproof.GManyHomology
import Disproof.AQStrip
import Disproof.AQShort

/-!
# Integral and rational ranks for transport in every positive degree

A rational filling of a nonzero integral combination would, after clearing
its finitely many denominators, give a forbidden integral filling.
-/
noncomputable section
namespace HTOrbit.G
open Cardinal CategoryTheory FiniteOrderTools Critical.Component
open HTNegative.Reverse

open HTNegative.Many in
theorem many_homology_Q (X : Strip.Obj) (k : ℕ) (h : ManyCycles X k) :
    ∃ v : (ℕ → Bool) → ↥(X.simplicial.homology (ModuleCat.of ℚ ℚ) (k+1)),
      LinearIndependent ℚ v := by
  obtain ⟨z, hz, hn⟩ := h
  suffices ∃ v : (ℕ → Bool) → ↥(X.simplicial.homology (ModuleCat.of ℚ ℚ) (k+1)),
      LinearIndependent ℤ v by
    obtain ⟨v, hv⟩ := this
    exact ⟨v, q_independent hv⟩
  apply q_independent_short ((qcomplex X).sc' (k+2) (k+1) k)
    ((qcomplex X).homologyIsoSc' (k+2) (k+1) k (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl)) (fun b => qcompare X (k+1) (qc (z b)))
  · intro b
    change (qcomplex X).d (k+1) k (qcompare X (k+1) (qc (z b))) = 0
    rw [qcompare_d X (z b), hz, map_zero, map_zero]
  · intro l t ht a i hi
    change ∀ w : (qcomplex X).X (k+2), (qcomplex X).d (k+2) (k+1) w ≠
      ∑ j, a j • qcompare X (k+1) (qc (z (t j)))
    intro w hw
    obtain ⟨v, rfl⟩ := (qcompare X (k+2)).surjective w
    obtain ⟨n, hn', y, hy⟩ := qc_clear v
    apply hn l t ht (fun j => n * a j) i (mul_ne_zero hn' hi) y
    apply qc_injective
    apply (qcompare X (k+1)).injective
    rw [← qcompare_d X, hy, map_zsmul, map_zsmul, hw, Finset.smul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_zsmul, mul_smul]

private theorem strip_rank (X : Strip.Obj) (p : ℕ) (hp : 0 < p)
    (h : ManyCycles X (p-1)) (hc : #(X.simplex p) ≤ #(ℕ → Bool)) :
    Module.rank ℤ ↥(X.simplicial.homology (ModuleCat.of ℤ ℤ) p) = 2 ^ ℵ₀ := by
  obtain _ | k := p
  · omega
  exact HTFamily.M.rank_continuum (simplicial_homology_card ℤ X k hc)
    (many_homology X k h)

private theorem strip_rank_Q (X : Strip.Obj) (p : ℕ) (hp : 0 < p)
    (h : ManyCycles X (p-1)) (hc : #(X.simplex p) ≤ #(ℕ → Bool)) :
    Module.rank ℚ ↥(X.simplicial.homology (ModuleCat.of ℚ ℚ) p) = 2 ^ ℵ₀ := by
  obtain _ | k := p
  · omega
  exact HTFamily.M.rank_continuum (simplicial_homology_card ℚ X k hc)
    (many_homology_Q X k h)

variable {d : Shape}

theorem plots_rank (h : ManyCycles (plots d) (d.p-1)) :
    Module.rank ℤ ↥((source (E d) (d.d+1)).homology (ModuleCat.of ℤ ℤ) d.p) = 2 ^ ℵ₀ :=
  strip_rank (plots d) d.p (NeZero.pos _) h (plots_card d d.p)

theorem joint_rank (h : ManyCycles (joint d) (d.p-1)) :
    Module.rank ℤ ↥((@FiniteTransport.simplicial (reg d) d.n).homology
      (ModuleCat.of ℤ ℤ) d.p) = 2 ^ ℵ₀ :=
  strip_rank (joint d) d.p (NeZero.pos _) h (joint_card d d.p)

theorem plots_rank_Q (h : ManyCycles (plots d) (d.p-1)) :
    Module.rank ℚ ↥((source (E d) (d.d+1)).homology (ModuleCat.of ℚ ℚ) d.p) = 2 ^ ℵ₀ :=
  strip_rank_Q (plots d) d.p (NeZero.pos _) h (plots_card d d.p)

theorem joint_rank_Q (h : ManyCycles (joint d) (d.p-1)) :
    Module.rank ℚ ↥((@FiniteTransport.simplicial (reg d) d.n).homology
      (ModuleCat.of ℚ ℚ) d.p) = 2 ^ ℵ₀ :=
  strip_rank_Q (joint d) d.p (NeZero.pos _) h (joint_card d d.p)

end HTOrbit.G
