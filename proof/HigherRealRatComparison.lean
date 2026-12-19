import HigherRealRatSource

/-!
# Rational comparison without a finite-dimensional restriction

Finite bar supports give a source subalgebra. The target is enlarged
by CE fillings for a basis of the source cycles. These choices disappear
from the conclusion on the original group maps.
-/

noncomputable section
namespace HaefligerThurston.RationalCE
open IntegralBar Double Hopf RationalCE.Local

variable {L M G H : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Group G] [Group H] {ts : Terms} {n : ℕ}

lemma associativity (S : Stage ts L G) : AssociativeOn ts L := by
  intro x y z
  apply S.exp.injective
  rw [S.product,S.product,S.product,S.product,mul_assoc]

variable [LieRing.IsNilpotent L] [LieRing.IsNilpotent M]

theorem rational_fill (ha : AssociativeOn ts L) (hb : AssociativeOn ts M)
    (ht : Normalized ts) {u : L →ₗ⁅ℚ⁆ M} (kill : WeightedCE.Kills u (n+1))
    (z : Chains ℚ (GroupOf ha) (n+1)) (hz : IntegralBar.d z = 0) :
    ∃ w : Chains ℚ (GroupOf hb) (n+2), IntegralBar.d w = IntegralBar.push (send ha hb u) z := by
  obtain ⟨U,hU,b,hb',eb⟩ := finite_source ha z hz
  obtain ⟨V,hV,v,ev,hv⟩ := finite_target (pre_kill kill U.incl)
  have := close_nil U
  have := close_nil V
  let a := close_assoc U ha
  let c := close_assoc V hb
  obtain ⟨w,hw⟩ := finite_fill a c ht hv b hb'
  refine ⟨IntegralBar.push (send c hb V.incl) w,?_⟩
  rw [IntegralBar.push_d,hw,← eb,push_comp,push_comp]
  have he : (send c hb V.incl).comp (send a c v) = (send ha hb u).comp (send a ha U.incl) := by
    unfold Double.send
    rw [Stage.map_comp, Stage.map_comp,ev]
  rw [he]

theorem stage_fill (S : Stage ts L G) (T : Stage ts M H)
    (ht : Normalized ts) {u : L →ₗ⁅ℚ⁆ M} (kill : WeightedCE.Kills u (n+1))
    (z : Chains ℚ G (n+1)) (hz : IntegralBar.d z = 0) :
    ∃ w : Chains ℚ H (n+2), IntegralBar.d w = IntegralBar.push (S.map T u) z := by
  let a := associativity S
  let b := associativity T
  let i := S.map (Exp.stage a) (LieHom.id : L →ₗ⁅ℚ⁆ L)
  let j := (Exp.stage b).map T (LieHom.id : M →ₗ⁅ℚ⁆ M)
  obtain ⟨w,hw⟩ := rational_fill a b ht kill (IntegralBar.push i z)
    (by rw [IntegralBar.push_d,hz,map_zero])
  refine ⟨IntegralBar.push j w,?_⟩
  rw [IntegralBar.push_d,hw,push_comp,push_comp]
  have he : (j.comp (send a b u)).comp i = S.map T u := by
    unfold i j Double.send
    rw [Stage.map_comp,Stage.map_comp];rfl
  rw [he]

open CategoryTheory groupHomology

theorem stage_zero (S : Stage ts L G) (T : Stage ts M H)
    (ht : Normalized ts) {u : L →ₗ⁅ℚ⁆ M} (kill : WeightedCE.Kills u (n+1)) :
    Hopf.rationalMap (S.map T u) (n+1) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using groupHomology_induction_on with
  | h x =>
    let A := rep ℚ G
    let B := rep ℚ H
    let f := S.map T u
    let C := chainsMap (A:=A) (B:=B) f (idCoeff ℚ f)
    have hv := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((inhomogeneousChains A).iCycles_d (n+1) n)) x
    rw [inhomogeneousChains.d_def] at hv
    obtain ⟨w,hw⟩ := stage_fill S T ht kill (iCycles A (n+1) x) hv
    rw [LinearMap.zero_apply,rationalMap,π_map_apply,cycle_fill]
    exact ⟨w,hw.trans (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i C (n+1))) x).symm⟩

end HaefligerThurston.RationalCE
