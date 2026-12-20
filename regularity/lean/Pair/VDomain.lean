import Pair.VBase
import Mathlib.MeasureTheory.Measure.Real

/-! # A common large domain for a countable family of measurable functions -/
namespace HTPair.V

open MeasureTheory
open scoped ENNReal

theorem bounded_domain {Z J : Type} [MeasurableSpace Z] [Countable J]
    {σ : Measure Z} [IsProbabilityMeasure σ] (P : Set Z) (hP : MeasurableSet P)
    (hp : ∀ᵐ z ∂σ, z ∈ P) (F : J → Z → ℝ) (hF : ∀ j, Measurable (F j)) :
    ∃ D : Set Z, MeasurableSet D ∧ D ⊆ P ∧ (3/4 : ℝ) ≤ σ.real D ∧
      ∀ j, ∃ C : ℝ, ∀ z ∈ D, |F j z| ≤ C := by
  obtain ⟨b, hb, hsum⟩ := HTOrbit.V.tiny_budget J (ENNReal.ofReal (1/4)) (by positivity)
  let E (j : J) (n : ℕ) := {z | (n : ℝ) < |F j z|}
  have hE (j : J) (n : ℕ) : MeasurableSet (E j n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hF j))
  have ht (j : J) : ∃ n : ℕ, σ (E j n) < ENNReal.ofReal (b j) := by
    have hm : Antitone (E j) := by
      intro m n h z hz
      exact lt_of_le_of_lt (show (m : ℝ) ≤ n from Nat.cast_le.mpr h)
        (show (n : ℝ) < |F j z| from hz)
    have hem : (⋂ n, E j n) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨n, hn⟩ := exists_nat_gt |F j z|
      exact hn.not_ge (le_of_lt (Set.mem_iInter.mp hz n))
    apply iInf_lt_iff.mp
    rw [← hm.measure_iInter (fun n => (hE j n).nullMeasurableSet)
      ⟨0, measure_ne_top σ _⟩, hem, measure_empty]
    exact ENNReal.ofReal_pos.mpr (hb j)
  choose N hN using ht
  let U := ⋃ j, E j (N j)
  have hU : σ U ≤ ENNReal.ofReal (1/4) :=
    (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => (hN j).le).trans hsum)
  let D := P ∩ Uᶜ
  have hD : MeasurableSet D :=
    hP.inter (MeasurableSet.iUnion fun j => hE j (N j)).compl
  refine ⟨D, hD, Set.inter_subset_left, ?_, ?_⟩
  · have hpc : σ Pᶜ = 0 := ae_iff.mp hp
    have hdc : σ Dᶜ ≤ ENNReal.ofReal (1/4) := by
      unfold D
      rw [Set.compl_inter, compl_compl]
      exact (measure_union_le _ _).trans (by rwa [hpc, zero_add])
    have hr : σ.real Dᶜ ≤ 1/4 := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdc).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rw [probReal_compl_eq_one_sub hD] at hr
    linarith
  · intro j
    refine ⟨N j, fun z hz => le_of_not_gt fun h => ?_⟩
    exact hz.2 (Set.mem_iUnion.mpr ⟨j, h⟩)

end HTPair.V
