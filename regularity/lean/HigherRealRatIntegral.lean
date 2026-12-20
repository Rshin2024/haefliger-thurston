import HigherRealRatComparison

/-!
# Integral vanishing for any normalized nilpotent models

An arbitrary finite bracket-polynomial model of a nilpotent Lie algebra
is a nilpotent group. This gives the torsion-free target for the
rational comparison in every degree.
-/

noncomputable section
namespace HaefligerThurston
open WeightedCE IntegralBar

namespace Hopf.Model
variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [Group H]

lemma stable_lcs (L : Type) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) :
    Stable (LieModule.lowerCentralSeries ℚ L L k).toSubmodule :=
  fun _ _ hy => LieSubmodule.lie_mem _ hy

variable (M : Model L H)
include M

lemma lower_bound (k : ℕ) :
    Dilation.level H k ≤ M.subgroup (stable_lcs L k) := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨y,rfl⟩ := M.exp.surjective x
    exact (M.exp_mem _ _).mpr (LieSubmodule.mem_top _)
  | succ k ih =>
    rw [Dilation.level,Subgroup.lowerCentralSeries_succ,Subgroup.commutator_le]
    intro x hx y _
    obtain ⟨u,hu,rfl⟩ := ih hx
    obtain ⟨v,rfl⟩ := M.exp.surjective y
    apply M.commutator_mem
    change ⁅u,v⁆ ∈ LieModule.lowerCentralSeries ℚ L L (k+1)
    rw [← lie_skew,LieModule.lowerCentralSeries_succ]
    apply Submodule.neg_mem (⁅(⊤ : LieIdeal ℚ L), LieModule.lowerCentralSeries ℚ L L k⁆).toSubmodule
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v) hu

theorem nilpotent [LieRing.IsNilpotent L] : Group.IsNilpotent H := by
  obtain ⟨k,hk⟩ := (LieModule.isNilpotent_iff ℚ L L).mp
    (inferInstance : LieRing.IsNilpotent L)
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨k,le_bot_iff.mp ?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := M.lower_bound k hx
  change y ∈ LieModule.lowerCentralSeries ℚ L L k at hy
  rw [hk,LieSubmodule.mem_bot] at hy
  rw [Subgroup.mem_bot,hy,M.exp_zero]

end Hopf.Model

namespace RationalCE
open Hopf

variable {L M G H : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Group G] [Group H] {ts : Terms} {n k : ℕ}
  [LieRing.IsNilpotent L] [LieRing.IsNilpotent M]

theorem integral_kills (S : Stage ts L G) (T : Stage ts M H)
    (ht : Normalized ts) {u : L →ₗ⁅ℚ⁆ M} (kill : WeightedCE.Kills u k) :
    IntegralBar.Kills (S.map T u) k := by
  intro n e z hz
  subst k
  have := T.model.nilpotent
  obtain ⟨m,hm,w,hw⟩ := IntegralBar.clear (S.map T u) (stage_zero S T ht kill) z hz
  exact primitive_fill (T.model.primitive _) _ (by rw [IntegralBar.push_d,hz,map_zero]) m hm w hw

theorem integral_zero (S : Stage ts L G) (T : Stage ts M H)
    (ht : Normalized ts) {u : L →ₗ⁅ℚ⁆ M} (kill : WeightedCE.Kills u (n+1)) :
    Hopf.induced (S.map T u) (n+1) = 0 :=
  IntegralBar.kills_zero _ (integral_kills S T ht kill)

end RationalCE
end HaefligerThurston
