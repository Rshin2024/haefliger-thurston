import FiniteDirect.StripBasic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The unnormalized differential is Mathlib's integral simplicial differential. -/
noncomputable section
namespace FiniteOrderTools.Strip
open CategoryTheory Simplicial Limits

abbrev integral := ModuleCat.of ℤ ℤ

namespace Obj
variable (X : Obj) {k : ℕ}

def simplicial : SSet.{0} where
  obj s := X.simplex s.unop.len
  map f := ↾fun x => X.pull f.unop.toOrderHom x
  map_id _ := ConcreteCategory.hom_ext _ _ (fun x => X.pull_id x)
  map_comp f g := ConcreteCategory.hom_ext _ _
    (fun x => (X.pull_comp f.unop.toOrderHom g.unop.toOrderHom x).symm)

lemma face_formula (i : Fin (k+2)) (x : X.simplex (k+1)) :
    X.simplicial.δ i x = X.face i x := rfl

abbrev complex := X.simplicial.chainComplex integral

def chainIso (k : ℕ) : ModuleCat.of ℤ (X.Ch k) ≅ X.complex.X k :=
  (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (X.simplex k)).coconePointUniqueUpToIso
    (X.simplicial.isColimitChainComplexXCofan integral k)

def compare (k : ℕ) : X.Ch k ≃ₗ[ℤ] X.complex.X k := (X.chainIso k).toLinearEquiv

lemma compare_gen (x : X.simplex k) :
    X.compare k (X.gen x) = (X.simplicial.ιChainComplex (R:=integral) x) (1:ℤ) := by
  have e := (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (X.simplex k)).comp_coconePointUniqueUpToIso_hom
    (X.simplicial.isColimitChainComplexXCofan integral k) (Discrete.mk x)
  exact congrArg (fun f => f.hom (1:ℤ)) e

lemma compare_d_gen (x : X.simplex (k+1)) :
    X.complex.d (k+1) k (X.compare (k+1) (X.gen x)) = X.compare k (X.d k (X.gen x)) := by
  rw [d_gen,map_sum]
  simp only [map_zsmul,compare_gen]
  have e := X.simplicial.ιChainComplex_d integral (n:=k) x
  have h := congrArg (fun f => f.hom (1:ℤ)) e
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sum,
    LinearMap.sum_apply,ModuleCat.hom_smul,LinearMap.smul_apply,face_formula] at h
  exact h

lemma compare_d (z : X.Ch (k+1)) :
    X.complex.d (k+1) k (X.compare (k+1) z) = X.compare k (X.d k z) := by
  rw [Obj.expand z,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,compare_d_gen]

lemma d_sq (z : X.Ch (k+2)) : X.d k (X.d (k+1) z) = 0 := by
  apply (X.compare k).injective
  rw [map_zero,←compare_d,←compare_d]
  exact ConcreteCategory.congr_hom (X.complex.d_comp_d (k+2) (k+1) k) _

theorem exact_iff (p : ℕ) :
    IsZero (X.simplicial.homology integral (p+1)) ↔
      ∀ z : X.Ch (p+1), X.d p z = 0 → ∃ w : X.Ch (p+2), X.d (p+1) w = z := by
  change IsZero (X.complex.homology (p+1)) ↔ _
  rw [←HomologicalComplex.exactAt_iff_isZero_homology,HomologicalComplex.exactAt_iff'
    _ (p+2) (p+1) p (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
      ShortComplex.moduleCat_exact_iff]
  change (∀ z : X.complex.X (p+1), X.complex.d (p+1) p z = 0 →
    ∃ w : X.complex.X (p+2), X.complex.d (p+2) (p+1) w = z) ↔ _
  constructor
  · intro h z hz
    obtain ⟨w,e⟩ := h (X.compare _ z) (by rw [compare_d,hz,map_zero])
    obtain ⟨u,rfl⟩ := (X.compare _).surjective w
    exact ⟨u,(X.compare _).injective ((X.compare_d u).symm.trans e)⟩
  intro h z hz
  obtain ⟨u,rfl⟩ := (X.compare _).surjective z
  rw [compare_d] at hz
  obtain ⟨v,rfl⟩ := h u ((X.compare _).injective (hz.trans (map_zero _).symm))
  exact ⟨X.compare _ v,X.compare_d v⟩

theorem acyclic_iff (N : ℕ) :
    Acyclic X N ↔ ∀ k : ℕ, 0 < k → k ≤ N → IsZero (X.simplicial.homology integral k) := by
  constructor
  · rintro h (_ | p) hk hn
    · exact (lt_irrefl _ hk).elim
    exact (X.exact_iff p).mpr (h p hn)
  exact fun h p hp => (X.exact_iff p).mp (h _ (Nat.succ_pos _) hp)

end Obj
end FiniteOrderTools.Strip
