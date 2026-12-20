import Range.SExpandBase
import Range.SCubeSupport
import Range.TCell

/-! Canonical finite expansions of the prism template and its signed facets. -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples
open scoped Classical

theorem W_cell_legal {B p : ℕ} (s : Cell p B (p+1))
    (h : coeff (List.ofFn s.V) (W B p) ≠ 0) :
    ∀ i j, (s.V i).2 j ≤ B^(s.V i).1 := by
  intro i
  exact ((W_support B p _ h).2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).1

theorem W_expand (B p : ℕ) (hB : 1 ≤ B) :
    W B p = ∑ s : Cell p B (p+1), coeff (List.ofFn s.V) (W B p) • word (List.ofFn s.V) := by
  refine expand_raw (fun s : Cell p B (p+1) => List.ofFn s.V)
    (List.ofFn_injective.comp Cell.V_injective) _ ?_
  intro v hv
  obtain ⟨hl, h0, ht⟩ := W_support B p v hv
  obtain ⟨V, hV, hn, htag, hoff⟩ := normalized_tuple hB v hl h0 ht
  exact ⟨Cell.mk V le_rfl hn htag hoff, hV⟩

theorem boundary_W_expand (B p : ℕ) (hB : 1 ≤ B) (a : Addr p) :
    boundary _ (reindex (join B a) (W B p)) =
      ∑ s : Cell p B (p+1), coeff (List.ofFn s.V) (W B p) •
        ∑ i : Fin (p+2), (-1:ℤ)^i.val •
          word (List.ofFn (fun j => join B a (s.V (i.succAbove j)))) := by
  conv_lhs => rw [W_expand B p hB, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_zsmul, map_zsmul, boundary_join_word]

theorem reindex_boundary_W_expand (B p : ℕ) (hB : 1 ≤ B) (a : Addr p) :
    reindex (join B a) (boundary _ (W B p)) =
      ∑ s : Cell p B (p+1), coeff (List.ofFn s.V) (W B p) •
        ∑ i : Fin (p+2), (-1:ℤ)^i.val •
          word (List.ofFn (fun j => join B a (s.V (i.succAbove j)))) := by
  rw [reindex_boundary, boundary_W_expand B p hB]

theorem coeff_boundary_W_expand (B p : ℕ) (hB : 1 ≤ B) (a : Addr p)
    (V : Fin (p+1) → Addr p) :
    coeff (List.ofFn V) (boundary _ (reindex (join B a) (W B p))) =
      ∑ s : Cell p B (p+1), ∑ i : Fin (p+2),
        if (fun j => join B a (s.V (i.succAbove j))) = V
        then (-1:ℤ)^i.val * coeff (List.ofFn s.V) (W B p) else 0 := by
  rw [boundary_W_expand B p hB, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_zsmul, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, coeff_word]
  by_cases h : (fun j => join B a (s.V (i.succAbove j))) = V
  · rw [ite_eq_left (congrArg List.ofFn h), ite_eq_left h]
    simp [mul_comm]
  · have h' : List.ofFn (fun j => join B a (s.V (i.succAbove j))) ≠ List.ofFn V :=
      fun e => h (List.ofFn_injective e)
    rw [ite_eq_right h', ite_eq_right h, smul_zero, smul_zero]

end HTRange.S
