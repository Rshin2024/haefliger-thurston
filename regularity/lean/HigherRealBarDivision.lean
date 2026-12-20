import HigherRealBarDual

/-!
# Integral homology of uniquely divisible nilpotent groups

We apply the preceding cochain theorem to the quotient of bar chains
by boundaries and multiples. It gives both division and absence of
torsion, directly in mathlib's integral group homology.
-/

noncomputable section
namespace HaefligerThurston.IntegralBar
open Homogeneous CategoryTheory groupHomology

variable {G : Type} [Group G] [Group.IsNilpotent G] {n m : ℕ}

theorem divide (hG : UniquePower G m) (hm : 0 < m)
    (w : Chains ℤ G (n+1)) (z : Chains ℤ G n) (hw : d w = m • z) :
    ∃ (u : Chains ℤ G (n+2)) (y : Chains ℤ G (n+1)), d u + m • y = w ∧ d y = z := by
  let B : Submodule ℤ (Chains ℤ G (n+1)) :=
    LinearMap.range d ⊔ LinearMap.range (m • LinearMap.id)
  let A := (Chains ℤ G (n+1)) ⧸ B
  have hA : Exponent A m := by
    intro a
    obtain ⟨x,rfl⟩ := B.mkQ_surjective a
    rw [← map_nsmul]
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    exact Submodule.mem_sup.mpr ⟨0,Submodule.zero_mem _,_,⟨x,rfl⟩,zero_add _⟩
  have hc (u : Chains ℤ G (n+2)) : B.mkQ (d u) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    exact Submodule.mem_sup.mpr ⟨_,⟨u,rfl⟩,0,Submodule.zero_mem _,add_zero _⟩
  obtain ⟨b,hb⟩ := exact_dual (nilpotent hG hA (Nat.succ_pos n)) B.mkQ hc
  have he : B.mkQ w = 0 := by rw [← hb,hw,map_nsmul,hA]
  obtain ⟨_,⟨u,rfl⟩,_,⟨y,rfl⟩,hu⟩ :=
    Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero B).mp he)
  change d u + m • y = w at hu
  refine ⟨u,y,hu,?_⟩
  rw [← hu,map_add,square,zero_add,map_nsmul] at hw
  ext x
  apply nsmul_right_injective hm.ne'
  simpa only [Finsupp.smul_apply] using DFunLike.congr_fun hw x

theorem homology_torsion_free (hG : UniquePower G m) (hm : 0 < m)
    (x : Hopf.Homology G n) (hx : m • x = 0) : x = 0 := by
  induction x using groupHomology_induction_on with
  | h v =>
    rw [← map_nsmul,cycle_fill] at hx
    obtain ⟨w,hw⟩ := hx
    rw [map_nsmul] at hw
    obtain ⟨_,y,_,hy⟩ := divide hG hm w _ hw
    exact (cycle_fill _).mpr ⟨y,hy⟩

theorem homology_divisible (hG : UniquePower G m) (hm : 0 < m)
    (x : Hopf.Homology G (n+1)) : ∃ y, m • y = x := by
  induction x using groupHomology_induction_on with
  | h v =>
    let E := rep ℤ G
    have hv := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((inhomogeneousChains E).iCycles_d (n+1) n)) v
    rw [inhomogeneousChains.d_def] at hv
    obtain ⟨u,z,hu,hz⟩ := divide hG hm (iCycles E (n+1) v) 0 (by rw [smul_zero]; exact hv)
    have hd : (inhomogeneousChains E).d (n+1) n z = 0 := by
      rw [inhomogeneousChains.d_def];exact hz
    let y := cyclesMk (A:=E) (n+1) n (ChainComplex.next_nat_succ n) z hd
    have he : iCycles E (n+1) y = z := iCycles_mk _ _ _
    refine ⟨π E (n+1) y, ?_⟩
    rw [eq_comm,← sub_eq_zero,← map_nsmul,← map_sub,cycle_fill]
    exact ⟨u,by rw [map_sub,map_nsmul,he,← hu,add_sub_cancel_right]⟩

theorem homology_power (hG : UniquePower G m) (hm : 0 < m) :
    Function.Bijective (fun x : Hopf.Homology G (n+1) => m • x) := by
  constructor
  · intro x y he
    exact sub_eq_zero.mp (homology_torsion_free hG hm (x-y) (by
      rw [smul_sub,sub_eq_zero];exact he))
  · exact homology_divisible hG hm

theorem primitive (hG : ∀ m, 0 < m → UniquePower G m) : Primitive G n :=
  fun x m hm => homology_torsion_free (hG m hm) hm x

end HaefligerThurston.IntegralBar
