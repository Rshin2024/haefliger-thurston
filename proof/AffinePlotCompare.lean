import AffinePlotSimplicial
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Comparison with Mathlib's integral simplicial homology

The free integral module on smooth plots is canonically the categorical
coproduct used by `SSet.chainComplex`. This identifies the three- and
four-term linear maps with Mathlib's alternating face differentials.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot
open CategoryTheory Simplicial Limits

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev integral := ModuleCat.of ℤ ℤ
abbrev complex := (simplicial E).chainComplex integral

def chainIso (n : ℕ) : ModuleCat.of ℤ (Chain E n) ≅ (complex E).X n :=
  (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (Plot E n)).coconePointUniqueUpToIso
    ((simplicial E).isColimitChainComplexXCofan integral n)

def compare (n : ℕ) : Chain E n ≃ₗ[ℤ] (complex E).X n :=
  (chainIso E n).toLinearEquiv

variable {E}

lemma compare_atom {n : ℕ} (σ : Plot E n) :
    compare E n (atom σ) = ((simplicial E).ιChainComplex (R:=integral) σ) (1:ℤ) := by
  have e := (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (Plot E n)).comp_coconePointUniqueUpToIso_hom
    ((simplicial E).isColimitChainComplexXCofan integral n) (Discrete.mk σ)
  exact congrArg (fun f => f.hom (1:ℤ)) e

lemma compare_d_atom {n : ℕ} (σ : Plot E (n+1)) :
    (complex E).d (n+1) n (compare E (n+1) (atom σ)) =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • compare E n (atom (σ.face i)) := by
  simp only [compare_atom]
  have e := (simplicial E).ιChainComplex_d integral (n:=n) σ
  have h := congrArg (fun f => f.hom (1:ℤ)) e
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sum,
    LinearMap.sum_apply,ModuleCat.hom_smul,LinearMap.smul_apply,face_eq] at h
  exact h

lemma compare_d₂ (v : Chain E 2) :
    (complex E).d 2 1 (compare E 2 v) = compare E 1 (d₂ v) := by
  have he : v = ∑ σ ∈ v.support, v σ • atom σ := by
    simp only [atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul]
  apply congrArg (v σ • ·)
  rw [compare_d_atom,d₂_atom,map_add,map_sub,Fin.sum_univ_three]
  norm_num [sub_eq_add_neg]

lemma compare_d₃ (v : Chain E 3) :
    (complex E).d 3 2 (compare E 3 v) = compare E 2 (d₃ v) := by
  have he : v = ∑ σ ∈ v.support, v σ • atom σ := by
    simp only [atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul]
  apply congrArg (v σ • ·)
  rw [compare_d_atom,d₃_atom,map_sub,map_add,map_sub,Fin.sum_univ_four]
  norm_num [sub_eq_add_neg]

theorem isZero_homology_of_exact (h : (d₂ (E:=E)).ker = (d₃ (E:=E)).range) :
    IsZero ((simplicial E).homology integral 2) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [HomologicalComplex.exactAt_iff' _ 3 2 1 (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (complex E).d 2 1 x = 0 at hx
  change ∃ y, (complex E).d 3 2 y = x
  obtain ⟨v,rfl⟩ := (compare E 2).surjective x
  rw [compare_d₂] at hx
  have hv : v ∈ (d₂ (E:=E)).ker :=
    (compare E 1).injective (hx.trans (map_zero _).symm)
  rw [h] at hv
  obtain ⟨w,rfl⟩ := hv
  exact ⟨compare E 3 w,compare_d₃ w⟩

end HaefligerThurston.AffinePlot
