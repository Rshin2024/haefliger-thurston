import HigherRealRatCochain

/-!
# Direct rational comparison in finite dimension

The implication is stated for explicit bar cycles. We separate points
from the boundary subspace by an ordinary rational linear functional.
-/

noncomputable section
namespace HaefligerThurston.RationalCE
open IntegralBar Homogeneous WeightedCE Hopf Double

variable {G H : Type} [Group G] [Group H] {n : ℕ}

lemma edges_natural (f : G →* H) (v : Vec G (n+1)) :
    edges (f ∘ v) = f ∘ edges v := by
  ext i; simp [edges]

lemma cochain_pull (f : G →* H) (q : Chains ℚ H n →ₗ[ℚ] ℚ) :
    pull f (cochain q) = cochain (q.comp (push f)) := by
  ext v
  rw [pull_apply,cochain,cochain,LinearMap.comp_apply,IntegralBar.push_gen,edges_natural]

lemma fill_dual (f : G →* H)
    (h : ∀ a : C H ℚ (n+2), Homogeneous.Inv a → δ a = 0 →
      Homogeneous.Exact (pull f a))
    (z : Chains ℚ G (n+1)) (hz : IntegralBar.d z = 0) :
    ∃ w : Chains ℚ H (n+2), IntegralBar.d w = push f z := by
  let U : Submodule ℚ (Chains ℚ H (n+1)) := LinearMap.range IntegralBar.d
  suffices push f z ∈ U from this
  by_contra hn
  have he : U.mkQ (push f z) ≠ 0 := fun hy => hn ((Submodule.Quotient.mk_eq_zero U).mp hy)
  obtain ⟨ell,hell⟩ := Module.Projective.exists_dual_eq_one ℚ he
  let q := ell.comp U.mkQ
  have hd (w : Chains ℚ H (n+2)) : q (IntegralBar.d w) = 0 := by
    change ell (U.mkQ _) = _
    rw [show U.mkQ (IntegralBar.d w) = 0 from
      (Submodule.Quotient.mk_eq_zero U).mpr ⟨w,rfl⟩,map_zero]
  have hc : δ (cochain q) = 0 := by
    rw [cochain_d];exact funext fun _ => hd _
  obtain ⟨b,hb,db⟩ := h _ (cochain_inv q) hc
  have ht := eval_δ (R:=ℚ) b hb
  rw [db,cochain_pull,eval_cochain] at ht
  have hv := DFunLike.congr_fun ht z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,hz,map_zero] at hv
  exact one_ne_zero (hell.symm.trans hv)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [FiniteDimensional ℚ L] [FiniteDimensional ℚ M]
  [LieRing.IsNilpotent L] [LieRing.IsNilpotent M] {ts : Terms}

theorem finite_fill (ha : AssociativeOn ts L) (hb : AssociativeOn ts M)
    (ht : Normalized ts) {u : L →ₗ⁅ℚ⁆ M} (kill : WeightedCE.Kills u (n+1))
    (z : Chains ℚ (GroupOf ha) (n+1)) (hz : IntegralBar.d z = 0) :
    ∃ w : Chains ℚ (GroupOf hb) (n+2), IntegralBar.d w = push (send ha hb u) z :=
  fill_dual _ (fun _ => exact_pullback ha hb ht kill) z hz

end HaefligerThurston.RationalCE
