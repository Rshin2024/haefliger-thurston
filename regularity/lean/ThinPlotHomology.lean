import ThinPlotOne
import AffinePlotCompare

/-!
# Integral simplicial homology of the full thin array model

The proof of vanishing in degree one includes the finite slots. It
uses the unnormalized simplicial chain complex in Mathlib.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open CategoryTheory Simplicial Limits

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {a : Weight I} {n p : ℕ}

abbrev complex (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] :=
  (simultaneous a D P).chainComplex AffinePlot.integral

def chainIso (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] (n : ℕ) :
    ModuleCat.of ℤ (Chains a D P n) ≅ (complex a D P).X n :=
  (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (Simplex a D P n)).coconePointUniqueUpToIso
    ((simultaneous a D P).isColimitChainComplexXCofan AffinePlot.integral n)

def compare (n : ℕ) : Chains a D P n ≃ₗ[ℤ] (complex a D P).X n :=
  (chainIso a D P n).toLinearEquiv

lemma compare_atom (σ : Simplex a D P n) :
    compare n (generator σ) =
      ((simultaneous a D P).ιChainComplex (R:=AffinePlot.integral) σ) (1:ℤ) := by
  have e := (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (Simplex a D P n)).comp_coconePointUniqueUpToIso_hom
    ((simultaneous a D P).isColimitChainComplexXCofan AffinePlot.integral n) (Discrete.mk σ)
  exact congrArg (fun f => f.hom (1:ℤ)) e

lemma compare_d_atom (σ : Simplex a D P (n+1)) :
    (complex a D P).d (n+1) n (compare (n+1) (generator σ)) =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • compare n (generator (σ.face i)) := by
  simp only [compare_atom]
  have e := (simultaneous a D P).ιChainComplex_d AffinePlot.integral (n:=n) σ
  have h := congrArg (fun f => f.hom (1:ℤ)) e
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sum,
    LinearMap.sum_apply,ModuleCat.hom_smul,LinearMap.smul_apply,face_eq] at h
  exact h

theorem compare_d (v : Chains a D P (n+1)) :
    (complex a D P).d (n+1) n (compare (n+1) v) = compare n (boundary n v) := by
  have he : v = ∑ σ ∈ v.support, v σ • generator σ := by
    simp only [generator,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,compare_d_atom,boundary_generator]
  simp only [map_sum,map_zsmul]

theorem square_zero (v : Chains a D P (n+2)) :
    boundary n (boundary (n+1) v) = 0 := by
  apply (compare n).injective
  rw [map_zero,← compare_d,← compare_d]
  have h := (complex a D P).d_comp_d (n+2) (n+1) n
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) _

theorem homology_iff_fill :
    IsZero ((simultaneous a D P).homology (ModuleCat.of ℤ ℤ) (p+1)) ↔
      ∀ v : Chains a D P (p+1), boundary p v = 0 →
        ∃ u : Chains a D P (p+2), boundary (p+1) u = v := by
  change IsZero ((complex a D P).homology (p+1)) ↔ _
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (p+2) (p+1) p
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h v hv
    have e : (complex a D P).d (p+1) p (compare (p+1) v) = 0 := by
      rw [compare_d,hv,map_zero]
    obtain ⟨x,hx⟩ := h _ e
    change (complex a D P).d (p+2) (p+1) x = compare (p+1) v at hx
    obtain ⟨u,rfl⟩ := (compare (a:=a) (D:=D) (P:=P) (p+2)).surjective x
    rw [compare_d] at hx
    exact ⟨u,(compare _).injective hx⟩
  · intro h x hx
    change (complex a D P).d (p+1) p x = 0 at hx
    change ∃ y, (complex a D P).d (p+2) (p+1) y = x
    obtain ⟨v,rfl⟩ := (compare (a:=a) (D:=D) (P:=P) (p+1)).surjective x
    rw [compare_d] at hx
    obtain ⟨u,rfl⟩ := h v ((compare p).injective (hx.trans (map_zero _).symm))
    exact ⟨compare (p+2) u,compare_d u⟩

theorem homology_one (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    IsZero ((simultaneous a D P).homology (ModuleCat.of ℤ ℤ) 1) :=
  homology_iff_fill.mpr (fun v _ => fill_one v)

end HaefligerThurston.ThinArray
