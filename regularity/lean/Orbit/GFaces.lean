import Orbit.GBase
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The faces and successive ratios of the staircase cube

All other colors fix both a moved point and its image. Thus the
pointwise corner description determines the requisite right multipliers.
-/
noncomputable section
namespace HTOrbit.G
variable {d : Shape} {f : Colors d}

private lemma moved_image {j : Fin d.p} {x : E d} (h : f j x ≠ x) :
    f j (f j x) ≠ f j x := fun e => h ((f j).injective e)

private lemma rotate_max {p : ℕ} [NeZero p] (i : Fin p) :
    i.val ≤ ((finRotate p).symm 0).val := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  have he : (finRotate (m+1)).symm 0 = Fin.last m :=
    (finRotate (m+1)).symm_apply_eq.mpr finRotate_last.symm
  rw [he, Fin.val_last]
  omega

namespace Corners
variable (V : Corners f)

/-- Rotating the first color to the end gives the opposite outer face
after a common right multiplication. -/
theorem ends (ha : Apart f) (σ : Order d) (i : Fin d.p) :
    V.v (σ * finRotate d.p) i.castSucc = V.v σ i.succ * f (σ 0) := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  by_cases h : ∀ j, f j x = x
  · rw [h, V.fixed x h, V.fixed x h]
  obtain ⟨j,hj⟩ := not_forall.mp h
  have he : (σ * finRotate d.p).symm j = (finRotate d.p).symm (σ.symm j) := rfl
  rw [V.moved x j hj, he, Fin.val_castSucc]
  by_cases e : j = σ 0
  · subst j
    rw [V.moved _ _ (moved_image hj), Equiv.symm_apply_apply,
      ite_eq_left (rotate_max i), ite_eq_right (by simp)]
  · have hn : σ.symm j ≠ 0 := fun h => e (σ.symm_apply_eq.mp h)
    rw [(ha j (σ 0) e x).resolve_left hj, V.moved x j hj,
      coe_finRotate_symm_of_ne_zero hn, Fin.val_succ]
    have hpos := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hn)
    exact if_congr (by omega) rfl rfl

/-- After deleting the intermediate vertex, exchanging the colors on
its two adjacent steps leaves the ordered face unchanged. -/
theorem inside (σ : Order d) (j : Fin (d.p+1)) (a : 0 < j.val) (b : j.val < d.p)
    (i : Fin d.p) :
    V.v σ (j.succAbove i) =
      V.v (σ * Equiv.swap (⟨j.val-1,by omega⟩ : Fin d.p) ⟨j.val,b⟩) (j.succAbove i) := by
  apply Equiv.ext
  intro x
  by_cases h : ∀ l, f l x = x
  · rw [V.fixed x h, V.fixed x h]
  obtain ⟨l,hl⟩ := not_forall.mp h
  let u : Fin d.p := ⟨j.val-1,by omega⟩
  let v : Fin d.p := ⟨j.val,b⟩
  have he : (σ * Equiv.swap u v).symm l = Equiv.swap u v (σ.symm l) := rfl
  have hne := j.succAbove_ne i
  have hcut : (j.succAbove i).val ≤ (σ.symm l).val ↔
      (j.succAbove i).val ≤ (Equiv.swap u v (σ.symm l)).val := by
    by_cases hu : σ.symm l = u
    · rw [hu, Equiv.swap_apply_left]
      change (j.succAbove i).val ≤ j.val - 1 ↔ (j.succAbove i).val ≤ j.val
      omega
    by_cases hv : σ.symm l = v
    · rw [hv, Equiv.swap_apply_right]
      change (j.succAbove i).val ≤ j.val ↔ (j.succAbove i).val ≤ j.val - 1
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  rw [V.moved x l hl, V.moved x l hl, he]
  exact if_congr hcut rfl rfl

/-- The ratio of two consecutive corners is the color of that step. -/
theorem ratio (ha : Apart f) (σ : Order d) (i : Fin d.p) :
    V.v σ i.castSucc * (V.v σ i.succ)⁻¹ = f (σ i) := by
  suffices h : V.v σ i.castSucc = f (σ i) * V.v σ i.succ by
    rw [h, mul_inv_cancel_right]
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  by_cases h : ∀ j, f j x = x
  · rw [V.fixed x h, V.fixed x h, h]
  obtain ⟨j,hj⟩ := not_forall.mp h
  rw [V.moved x j hj, V.moved x j hj]
  by_cases e : j = σ i
  · subst j
    simp
  · have hn : σ.symm j ≠ i := fun h => e (σ.symm_apply_eq.mp h)
    have he : i.castSucc.val ≤ (σ.symm j).val ↔ i.succ.val ≤ (σ.symm j).val := by
      rw [Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [he]
    split
    · exact ((ha j (σ i) e (f j x)).resolve_left (moved_image hj)).symm
    · exact ((ha j (σ i) e x).resolve_left hj).symm

end Corners
end HTOrbit.G
