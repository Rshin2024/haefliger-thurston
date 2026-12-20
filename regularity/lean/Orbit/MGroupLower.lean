import Orbit.MDefs
import Disproof.AQCast
import Disproof.AQShort
import Orbit.MGroupCast

/-! # Independent integral and rational classes from nonbounding finite sums -/
noncomputable section
namespace HTOrbit.M
open CategoryTheory groupHomology
open groupHomology.inhomogeneousChains (d d_def)
open HTNegative.Many (qc qc_injective qc_clear q_independent q_independent_short)

private theorem independent_short {R : Type} [Ring R]
    {A : ModuleCat.{0} R} (S : ShortComplex (ModuleCat.{0} R))
    (iso : A ≅ S.homology) (z : Branch → S.X₂) (hz : ∀ b, S.g (z b) = 0)
    (h : ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
      ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
      ∀ w : S.X₁, S.f w ≠ ∑ j, a j • z (t j)) :
    ∃ v : Branch → A, LinearIndependent ℤ v := by
  let c : Branch → LinearMap.ker S.g.hom := fun b => ⟨z b, hz b⟩
  let L := LinearMap.range S.moduleCatToCycles
  let e : (LinearMap.ker S.g.hom ⧸ L) ≃ₗ[R] A :=
    (iso ≪≫ S.moduleCatHomologyIso).toLinearEquiv.symm
  refine ⟨fun b => e (L.mkQ (c b)), ?_⟩
  apply HTNegative.Many.independent
  intro l t ht a i hi he
  have hq : L.mkQ (∑ j, a j • c (t j)) = 0 := by
    apply e.injective
    simpa only [map_sum, map_zsmul, map_zero] using he
  have hr : (∑ j, a j • c (t j)) ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hq
  obtain ⟨w,hw⟩ := hr
  apply h l t ht a i hi w
  have hh := congrArg (LinearMap.ker S.g.hom).subtype hw
  simp only [map_sum, map_zsmul] at hh
  exact hh

/-- A single integral nonboundary test suffices over both coefficient rings. -/
theorem group_lower {G : Type} [Group G] {p : ℕ} (v : Branch → Bar G (p+1))
    (hc : ∀ b, (d (Rep.trivial ℤ G ℤ) p).hom (v b) = 0)
    (hi : ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
      ∀ (z : Fin l → ℤ) (i : Fin l), z i ≠ 0 → ∀ w : Bar G (p+2),
        (d (Rep.trivial ℤ G ℤ) (p+1)).hom w ≠ ∑ j, z j • v (t j)) :
    (∃ V : Branch → ↥(groupHomology (Rep.trivial ℤ G ℤ) (p+1)), LinearIndependent ℤ V) ∧
    (∃ V : Branch → ↥(groupHomology (Rep.trivial ℚ G ℚ) (p+1)), LinearIndependent ℚ V) := by
  constructor
  · let C := inhomogeneousChains (Rep.trivial ℤ G ℤ)
    rw [show (groupHomology (Rep.trivial ℤ G ℤ) (p+1)).isModule =
      AddCommGroup.toIntModule ↥(groupHomology (Rep.trivial ℤ G ℤ) (p+1)) from
      Subsingleton.elim _ _]
    apply independent_short (C.sc' (p+2) (p+1) p)
      (C.homologyIsoSc' (p+2) (p+1) p (ComplexShape.prev_eq' _ rfl)
        (ComplexShape.next_eq' _ rfl)) v
    · intro b
      change (C.d (p+1) p).hom (v b) = 0
      rw [d_def]
      exact hc b
    · intro l t ht z i hzi
      change ∀ w : Bar G (p+2), (C.d (p+2) (p+1)).hom w ≠ ∑ j, z j • v (t j)
      rw [d_def]
      exact hi l t ht z i hzi
  · suffices ∃ V : Branch → ↥(groupHomology (Rep.trivial ℚ G ℚ) (p+1)),
        LinearIndependent ℤ V by
      obtain ⟨V,hV⟩ := this
      exact ⟨V, q_independent hV⟩
    let C := inhomogeneousChains (Rep.trivial ℚ G ℚ)
    apply q_independent_short (C.sc' (p+2) (p+1) p)
      (C.homologyIsoSc' (p+2) (p+1) p (ComplexShape.prev_eq' _ rfl)
        (ComplexShape.next_eq' _ rfl)) (fun b => qc (v b))
    · intro b
      change (C.d (p+1) p).hom (qc (v b)) = 0
      rw [d_def, ← qc_d, hc, map_zero]
    · intro l t ht z i hzi
      change ∀ w : (Fin (p+2) → G) →₀ ℚ, (C.d (p+2) (p+1)).hom w ≠
        ∑ j, z j • qc (v (t j))
      rw [d_def]
      intro w hw
      obtain ⟨n, hn, y, hy⟩ := qc_clear w
      apply hi l t ht (fun j => n * z j) i (mul_ne_zero hn hzi) y
      apply qc_injective
      rw [qc_d, hy, map_zsmul, hw, Finset.smul_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, mul_smul]

end HTOrbit.M
