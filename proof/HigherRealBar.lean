import HopfRational

/-!
# Unnormalized bar chains in all degrees

The differential and natural maps below are the actual inhomogeneous
mathlib chains for the trivial representation. In particular all chains
have finite support and retain degenerate simplices.
-/

noncomputable section
namespace HaefligerThurston.IntegralBar
open Module Finsupp CategoryTheory groupHomology

variable {R G H K : Type} [CommRing R] [Group G] [Group H] [Group K] {n : ℕ}

abbrev Chains (R G : Type) (n : ℕ) [CommRing R] := (Fin n → G) →₀ R
abbrev rep (R G : Type) [CommRing R] [Group G] := Rep.trivial R G R

abbrev d : Chains R G (n+1) →ₗ[R] Chains R G n :=
  (inhomogeneousChains.d (rep R G) n).hom

def idCoeff (R : Type) [CommRing R] (f : G →* H) : rep R G ⟶ Rep.res f (rep R H) := 𝟙 _

abbrev push (f : G →* H) : Chains R G n →ₗ[R] Chains R H n :=
  ((chainsMap (A:=rep R G) (B:=rep R H) f (idCoeff R f)).f n).hom

def gen (R : Type) [CommRing R] (x : Fin n → G) : Chains R G n := single x 1

lemma d_single (x : Fin (n+1) → G) (r : R) :
    d (single x r) = single (fun i => x i.succ) r +
      ∑ j : Fin (n+1), (-1:R)^(j.val+1) • single (Fin.contractNth j (·*·) x) r := by
  rw [d,inhomogeneousChains.d_single,Rep.trivial_ρ_apply]

lemma d_gen (x : Fin (n+1) → G) :
    d (gen R x) = gen R (fun i => x i.succ) +
      ∑ j : Fin (n+1), (-1:R)^(j.val+1) • gen R (Fin.contractNth j (·*·) x) :=
  d_single _ _

lemma d_zero (v : Chains R G 1) : d v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add _ _ h k => rw [map_add,h,k,add_zero]
  | single x r =>
    rw [d_single]
    have he (j : Fin (0+1)) : Fin.contractNth j (·*·) x = (fun i : Fin 0 => x i.succ) :=
      funext fun i => Fin.elim0 i
    simp [he]

lemma square (v : Chains R G (n+2)) : d (d v) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (inhomogeneousChains.d_comp_d (rep R G) n)) v

lemma push_single (f : G →* H) (x : Fin n → G) (r : R) :
    push f (single x r) = single (f ∘ x) r := by
  rw [push,chainsMap_f_single];rfl

lemma push_gen (f : G →* H) (x : Fin n → G) : push f (gen R x) = gen R (f ∘ x) :=
  push_single _ _ _

lemma push_comp (g : H →* K) (f : G →* H) (v : Chains R G n) :
    push g (push f v) = push (g.comp f) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | single x a => rw [push_single,push_single,push_single];rfl

lemma push_d (f : G →* H) (v : Chains R G (n+1)) :
    d (push f v) = push f (d v) := by
  have h := (chainsMap (A:=rep R G) (B:=rep R H) f (idCoeff R f)).comm (n+1) n
  rw [inhomogeneousChains.d_def,inhomogeneousChains.d_def] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) v

lemma class_zero (C : ChainComplex (ModuleCat R) ℕ) (z : C.cycles n) :
    C.homologyπ n z = 0 ↔ ∃ w : C.X (n+1), C.d (n+1) n w = C.iCycles n z := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.homology_π_ι n)) z
  change C.homologyι n (C.homologyπ n z) = C.pOpcycles n (C.iCycles n z) at h
  have hi : Function.Injective (C.homologyι n) := (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [←map_eq_zero_iff _ hi,h]
  have e := (C.sc n).moduleCat_pOpcycles_eq_zero_iff (C.iCycles n z)
  change C.pOpcycles n (C.iCycles n z) = 0 ↔
    ∃ w, C.d ((ComplexShape.down ℕ).prev n) n w = C.iCycles n z at e
  rw [ChainComplex.prev] at e
  exact e

lemma cycle_fill (z : cycles (rep R G) n) :
    π (rep R G) n z = 0 ↔ ∃ w : Chains R G (n+1), d w = iCycles (rep R G) n z := by
  have h := class_zero (inhomogeneousChains (rep R G)) z
  rw [inhomogeneousChains.d_def] at h
  exact h

abbrev hom (R : Type) [CommRing R] (f : G →* H) (n : ℕ) :=
  (groupHomology.map (A:=rep R G) (B:=rep R H) f (idCoeff R f) n).hom

/-- A zero map on actual group homology gives a finite bar filling. -/
theorem fill_of_zero (f : G →* H) (h : hom R f (n+1) = 0)
    (z : Chains R G (n+1)) (hz : d z = 0) :
    ∃ w : Chains R H (n+2), d w = push f z := by
  let E := rep R G
  let F := rep R H
  let C := chainsMap (A:=E) (B:=F) f (idCoeff R f)
  have hv : (inhomogeneousChains E).d (n+1) n z = 0 := by
    rw [inhomogeneousChains.d_def];exact hz
  let v := cyclesMk (A:=E) (n+1) n (ChainComplex.next_nat_succ n) z hv
  have he : iCycles E (n+1) v = z := iCycles_mk _ _ _
  have hm : hom R f (n+1) (π E (n+1) v) = 0 := by rw [h,LinearMap.zero_apply]
  rw [hom,π_map_apply,cycle_fill] at hm
  have hi := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i C (n+1))) v
  change iCycles F (n+1) (cyclesMap (B:=F) f (idCoeff R f) (n+1) v) =
    push f (iCycles E (n+1) v) at hi
  rw [he] at hi
  obtain ⟨w,hw⟩ := hm
  exact ⟨w,hw.trans hi⟩

end HaefligerThurston.IntegralBar
