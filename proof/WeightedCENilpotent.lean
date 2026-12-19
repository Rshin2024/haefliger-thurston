import WeightedCEBandLie
import Mathlib.Algebra.Lie.Nilpotent

/-!
# Nilpotence and the projection morphism of truncated graded Lie algebras
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {G : Grading L} {D : Grading M}
  {a b N U : ℤ} {ha : 0 ≤ a} {hb : 0 ≤ b}

namespace Slice

theorem weight_lcs (k : ℕ) {x : G.Slice a N ha}
    (hx : x ∈ LieModule.lowerCentralSeries ℚ (G.Slice a N ha) (G.Slice a N ha) k) :
    incl x ∈ G.lower (((k : ℤ)+1)*a) := by
  induction k generalizing x with
  | zero => simpa using lower_incl x
  | succ k ih =>
    rw [← LieSubmodule.mem_toSubmodule,LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y,_,x,hx,rfl⟩ := hz
      rw [incl_lie,show ((↑(k+1 : ℕ) : ℤ)+1)*a = a + ((k : ℤ)+1)*a by push_cast; ring]
      exact mask_lower _ (lower_pair (lower_incl y) (ih hx))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul q _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

theorem lcs_zero (G : Grading L) {k : ℕ} (h : N ≤ ((k : ℤ)+1)*a) :
    LieModule.lowerCentralSeries ℚ (G.Slice a N ha) (G.Slice a N ha) k = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  rw [LieSubmodule.mem_bot]
  apply incl_injective
  rw [map_zero,← fixed x]
  exact lower_killed (weight_lcs _ hx) h

theorem nilpotent (G : Grading L) (positive : 1 ≤ a) :
    LieRing.IsNilpotent (G.Slice a N ha) := by
  apply (LieModule.isNilpotent_iff ℚ _ _).mpr
  have h : (N.toNat : ℤ)+1 ≤ ((N.toNat : ℤ)+1)*a :=
    le_mul_of_one_le_right (by omega) positive
  exact ⟨N.toNat,lcs_zero G (by omega)⟩

end Slice

namespace GradedMap
variable (F : GradedMap G D)

lemma lower_image {x : L} (hx : x ∈ G.lower a) : F.f x ∈ D.lower a := by
  refine show x ∈ (D.lower a).comap F.f from Submodule.span_le.mpr ?_ hx
  rintro y ⟨t,ht,hy⟩
  exact pure_lower ht (F.degrees t y hy)

lemma mask_comm (N : ℤ) {x : L} (hx : x ∈ G.lower a) : F.f (G.mask N x) = D.mask N (F.f x) := by
  have h := F.commutes_cut N (lower_pos (single_mem hx))
  change ExteriorAlgebra.map F.f (G.cut N (ExteriorAlgebra.ι ℚ x)) =
    D.cut N (ExteriorAlgebra.map F.f (ExteriorAlgebra.ι ℚ x)) at h
  rwa [cut_single,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,
    cut_single,ExteriorAlgebra.ι_inj] at h

def projectLinear (hba : b ≤ a) :
    G.Slice a N ha →ₗ[ℚ] D.Slice b U hb where
  toFun x := ⟨D.mask U (F.f (Slice.incl x)),Submodule.mem_map.mpr
    ⟨_,lower_mono hba (F.lower_image (Slice.lower_incl x)),rfl⟩⟩
  map_add' := by
    intro x y
    apply Slice.incl_injective
    change D.mask U (F.f (Slice.incl (x+y))) =
      D.mask U (F.f (Slice.incl x)) + D.mask U (F.f (Slice.incl y))
    rw [map_add,map_add,map_add]
  map_smul' := by
    intro r x
    apply Slice.incl_injective
    change D.mask U (F.f (Slice.incl (r • x))) = r • D.mask U (F.f (Slice.incl x))
    rw [map_smul,map_smul,map_smul]

lemma projectLinear_incl (hba : b ≤ a) (x : G.Slice a N ha) :
    Slice.incl (F.projectLinear (U := U) (hb := hb) hba x) = D.mask U (F.f (Slice.incl x)) := rfl

def projection (hba : b ≤ a) (hUN : U ≤ N) :
    G.Slice a N ha →ₗ⁅ℚ⁆ D.Slice b U hb where
  toLinearMap := F.projectLinear hba
  map_lie' := by
    intro x y
    apply Slice.incl_injective
    change D.mask U (F.f (Slice.incl ⁅x,y⁆)) =
      Slice.incl ⁅F.projectLinear (hb := hb) (U := U) hba x,F.projectLinear hba y⁆
    have z := lower_closes ha _ (Slice.lower_incl x) _ (Slice.lower_incl y)
    have w := F.lie (Slice.incl x) Submodule.mem_top (Slice.incl y) Submodule.mem_top
    rw [err,sub_eq_zero] at w
    rw [Slice.incl_lie,Slice.incl_lie,F.projectLinear_incl,F.projectLinear_incl,
        F.mask_comm _ z,mask_twice hUN (F.lower_image z),← w,
        mask_bracket_lower U ha (F.lower_image (Slice.lower_incl x))
          (F.lower_image (Slice.lower_incl y))]

end GradedMap
end
end HaefligerThurston.WeightedCE.Grading
