import HigherRealRatPure
import Mathlib.Algebra.Lie.Nilpotent

/-! Reduction of a finite-dimensional nilpotent rational Lie algebra
by one central line. The section is linear and need not be a Lie map. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open Hopf

structure Fiber (L M : Type) [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] where
  x : L
  nz : x ≠ 0
  central : ∀ y : L, ⁅y,x⁆ = 0
  p : L →ₗ⁅ℚ⁆ M
  s : M →ₗ[ℚ] L
  ps : ∀ z, p (s z) = z
  ker : ∀ y, p y = 0 ↔ ∃ t : ℚ, t • x = y

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {ts : Terms}

namespace Fiber
variable (F : Fiber L M)
include F

lemma surj : Function.Surjective F.p := fun z => ⟨F.s z,F.ps z⟩

lemma assoc (h : AssociativeOn ts L) : AssociativeOn ts M := by
  intro x y z
  obtain ⟨a,rfl⟩ := F.surj x
  obtain ⟨b,rfl⟩ := F.surj y
  obtain ⟨c,rfl⟩ := F.surj z
  simpa only [law_hom] using congrArg F.p (h a b c)

lemma px : F.p F.x = 0 := (F.ker _).mpr ⟨1,one_smul _ _⟩

lemma diff (z : L) : ∃ t : ℚ, F.s (F.p z) = z+t • F.x := by
  obtain ⟨t,ht⟩ := (F.ker (F.s (F.p z) - z)).mp (by rw [map_sub,F.ps,sub_self])
  exact ⟨t, by rw [ht,add_sub_cancel]⟩

lemma smaller [FiniteDimensional ℚ L] [FiniteDimensional ℚ M] :
    Module.finrank ℚ M < Module.finrank ℚ L := by
  have hk : Nontrivial (LinearMap.ker F.p.toLinearMap) :=
    ⟨⟨⟨F.x,F.px⟩,0,fun he => F.nz (congrArg Subtype.val he)⟩⟩
  have hp := Module.finrank_pos (R:=ℚ) (M:=LinearMap.ker F.p.toLinearMap)
  have he := LinearMap.finrank_range_add_finrank_ker F.p.toLinearMap
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective F.p.toLinearMap from F.surj),
    finrank_top] at he
  omega

end Fiber

def oneLine {x : L} (hc : ∀ y : L, ⁅y,x⁆ = 0) : LieIdeal ℚ L where
  toSubmodule := Submodule.span ℚ {x}
  lie_mem := by
    intro y z hz
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [lie_smul,hc,smul_zero]
    exact Submodule.zero_mem _

def onto (I : LieIdeal ℚ L) : L →ₗ⁅ℚ⁆ (L ⧸ I) where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' := by intros;rfl

def fiber {x : L} (h : x ≠ 0) (hc : ∀ y : L, ⁅y,x⁆ = 0) :
    Fiber L (L ⧸ oneLine hc) := by
  let p := (oneLine hc).toSubmodule.mkQ
  have hp : Function.Surjective p := (oneLine hc).toSubmodule.mkQ_surjective
  let hs := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  exact ⟨x,h,hc,onto (oneLine hc),hs.choose, fun z => DFunLike.congr_fun hs.choose_spec z,
    fun _ => (Submodule.Quotient.mk_eq_zero (oneLine hc).toSubmodule).trans
      Submodule.mem_span_singleton⟩

theorem fiber_induction
    {Q : ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L], Prop}
    (base : ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
      [Subsingleton L], Q L)
    (step : ∀ (L M : Type) [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [FiniteDimensional ℚ L] [FiniteDimensional ℚ M], Fiber L M → Q M → Q L)
    (L : Type) [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
    [LieRing.IsNilpotent L] : Q L := by
  by_cases h : Subsingleton L
  · exact base L
  have hn := not_subsingleton_iff_nontrivial.mp h
  have : Nontrivial (LieAlgebra.center ℚ L) := LieAlgebra.non_trivial_center_of_isNilpotent
  obtain ⟨x,hx⟩ := exists_ne (0 : LieAlgebra.center ℚ L)
  have hnz : x.val ≠ 0 := fun h' => hx (Subtype.ext h')
  have hc := (LieModule.mem_maxTrivSubmodule ℚ L L x.val).mp x.property
  let B := L ⧸ oneLine hc
  let F : Fiber L B := fiber hnz hc
  have : LieRing.IsNilpotent B := F.surj.lieAlgebra_isNilpotent
  have hs := F.smaller
  exact step L B F (fiber_induction base step B)
termination_by Module.finrank ℚ L

end HaefligerThurston.RationalCE
