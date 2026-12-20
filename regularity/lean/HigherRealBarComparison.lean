import HigherRealBar

/-!
# The precise all-degree comparison used by the templates

The rational comparison square is the one already defined in HopfCE.
Only the absence of positive integer torsion in the target degree is
needed in addition. The passage from the rational filling to an
integral multiple is proved directly on finitely supported chains.
-/

noncomputable section
namespace HaefligerThurston.IntegralBar
open Module Finsupp CategoryTheory groupHomology

variable {G H : Type} [Group G] [Group H] {n : ℕ}

lemma rat_boundary (z : Chains ℤ G (n+1)) :
    Hopf.rationalize _ (d z) = d (Hopf.rationalize _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | single x r =>
    rw [d_single,Hopf.rationalize_single,d_single,map_add,map_sum,Hopf.rationalize_single]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul,Hopf.rationalize_single,←Int.cast_smul_eq_zsmul ℚ]
    simp only [Int.cast_pow,Int.cast_neg,Int.cast_one]

lemma rat_push (f : G →* H) (z : Chains ℤ G n) :
    Hopf.rationalize _ (push f z) = push f (Hopf.rationalize _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | single x r => rw [push_single,Hopf.rationalize_single,Hopf.rationalize_single,push_single]

theorem clear (f : G →* H) (h : hom ℚ f (n+1) = 0)
    (z : Chains ℤ G (n+1)) (hz : d z = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ w : Chains ℤ H (n+2), d w = m • push f z := by
  obtain ⟨v,hv⟩ := fill_of_zero f h (Hopf.rationalize _ z) (by rw [←rat_boundary,hz,map_zero])
  obtain ⟨m,hm,w,hw⟩ := Hopf.clear_denominators v
  refine ⟨m,hm,w,Hopf.rationalize_injective ?_⟩
  rw [rat_boundary,hw,map_nsmul,hv,map_nsmul,rat_push]

def Primitive (G : Type) [Group G] (k : ℕ) : Prop :=
  ∀ x : Hopf.Homology G k, ∀ m : ℕ, 0 < m → m • x = 0 → x = 0

lemma primitive_fill (h : Primitive H (n+1)) (z : Chains ℤ H (n+1)) (hz : d z = 0)
    (m : ℕ) (hm : 0 < m) (w : Chains ℤ H (n+2)) (hw : d w = m • z) :
    ∃ u : Chains ℤ H (n+2), d u = z := by
  let E := rep ℤ H
  have hv : (inhomogeneousChains E).d (n+1) n z = 0 := by
    rw [inhomogeneousChains.d_def];exact hz
  let v := cyclesMk (A:=E) (n+1) n (ChainComplex.next_nat_succ n) z hv
  have he : iCycles E (n+1) v = z := iCycles_mk _ _ _
  have hc : π E (n+1) (m • v) = 0 :=
    (cycle_fill _).mpr ⟨w,by rw [map_nsmul,he,hw]⟩
  rw [map_nsmul] at hc
  have h0 : π E (n+1) v = 0 := h _ m hm hc
  obtain ⟨u,hu⟩ := (cycle_fill _).mp h0
  exact ⟨u,hu.trans he⟩

def Kills (f : G →* H) (k : ℕ) : Prop :=
  ∀ (n : ℕ), k = n+1 → ∀ z : Chains ℤ G (n+1), d z = 0 →
    ∃ w : Chains ℤ H (n+2), d w = push f z

theorem kills_zero (f : G →* H) (h : Kills f (n+1)) : hom ℤ f (n+1) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using groupHomology_induction_on with
  | h x =>
    let E := rep ℤ G
    let F := rep ℤ H
    let C := chainsMap (A:=E) (B:=F) f (idCoeff ℤ f)
    have hv := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((inhomogeneousChains E).iCycles_d (n+1) n)) x
    rw [inhomogeneousChains.d_def] at hv
    obtain ⟨w,hw⟩ := h n rfl (iCycles E (n+1) x) hv
    rw [LinearMap.zero_apply,hom,π_map_apply,cycle_fill]
    exact ⟨w,hw.trans (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i C (n+1))) x).symm⟩

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {k : ℕ} {u : L →ₗ⁅ℚ⁆ M} {f : G →* H}

theorem compare (C : Hopf.Comparison u f k) (h : Primitive H k)
    (kill : WeightedCE.Kills u k) : Kills f k := by
  intro n e z hz
  subst k
  obtain ⟨m,hm,w,hw⟩ := clear f (C.zero kill) z hz
  exact primitive_fill h _ (by rw [push_d,hz,map_zero]) m hm w hw

theorem integral_zero (C : Hopf.Comparison u f (n+1)) (h : Primitive H (n+1))
    (kill : WeightedCE.Kills u (n+1)) : Hopf.induced f (n+1) = 0 :=
  kills_zero f (compare C h kill)

end HaefligerThurston.IntegralBar
