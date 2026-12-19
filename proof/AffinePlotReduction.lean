import AffinePlotInitial
import AffinePlotCompare

/-!
# An exact criterion in Mathlib's integral simplicial homology

The smooth plot homology in any positive degree vanishes if and
only if the controlled normalized bar representatives in that
degree admit smooth plot fillings at some admissible scales.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open CategoryTheory Limits Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

theorem compare_differential (v : Chain E (p+1)) :
    (complex E).d (p+1) p (compare E (p+1) v) = compare E p (differential p v) := by
  have he : v = ∑ σ ∈ v.support, v σ • atom σ := by
    simp only [atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,compare_d_atom,differential_atom]
  simp only [map_sum,map_zsmul]

theorem homology_iff_fill :
    IsZero ((simplicial E).homology (ModuleCat.of ℤ ℤ) (p+1)) ↔
      ∀ v : Chain E (p+1), differential p v = 0 →
        ∃ u : Chain E (p+2), differential (p+1) u = v := by
  change IsZero ((complex E).homology (p+1)) ↔ _
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (p+2) (p+1) p
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h v hv
    have e : (complex E).d (p+1) p (compare E (p+1) v) = 0 := by
      rw [compare_differential,hv,map_zero]
    obtain ⟨x,hx⟩ := h _ e
    change (complex E).d (p+2) (p+1) x = compare E (p+1) v at hx
    obtain ⟨u,rfl⟩ := (compare E (p+2)).surjective x
    rw [compare_differential] at hx
    exact ⟨u,(compare E (p+1)).injective hx⟩
  · intro h x hx
    change (complex E).d (p+1) p x = 0 at hx
    change ∃ y, (complex E).d (p+2) (p+1) y = x
    obtain ⟨v,rfl⟩ := (compare E (p+1)).surjective x
    rw [compare_differential] at hx
    obtain ⟨u,rfl⟩ := h v ((compare E p).injective (hx.trans (map_zero _).symm))
    exact ⟨compare E (p+2) u,compare_differential u⟩

variable [FiniteDimensional ℝ E]

theorem homology_iff_local :
    IsZero ((simplicial E).homology (ModuleCat.of ℤ ℤ) (p+1)) ↔ LocalFilling E (p+1) := by
  rw [homology_iff_fill]
  refine ⟨?_,fill_of_local⟩
  intro h b
  refine ⟨1,zero_lt_one,2*((p+1:ℕ):ℝ)*1+1,by linarith,1,?_⟩
  exact Eventually.of_forall (fun _ _ hz => h _ hz.lift_cycle)

end HaefligerThurston.AffinePlot.Stairs
