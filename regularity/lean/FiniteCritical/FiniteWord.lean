import FiniteCritical.CorrectRows

/-! # The exact fixed-first conclusion from the uniform halving estimate

This links the permutation, finite jet, infinite product, disjoint sum,
and finite row-order arguments of section 8. The size threshold depends
on the row program and the support radius, never on the input map.
-/

noncomputable section
namespace Critical

open Equiv Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {r : ℕ}

theorem Rows.fixedLocal (h : Rows E r) (hr : 1 ≤ r) : FixedLocal E r := by
  obtain ⟨R,C,d,F,hR,hC,hd,hF,grow⟩ := h
  have R0 := zero_le_one.trans hR
  obtain ⟨B,t,hB,ht,align_rows⟩ := align hr hR hC F hF
  obtain ⟨l,hl,z,T,hl',hq,hs,htrack,hT⟩ :=
    Pack.track E r (by norm_num : (1/2:ℝ)<1) R0
  let is := List.finRange F.length
  let cost := budget r is.length * B
  let D := is.map F.get ++ [T]
  have cost_ge : 1 ≤ cost := one_le_mul_of_one_le_of_one_le (budget_ge ..) hB
  have cost_pos := zero_lt_one.trans_le cost_ge
  have S := Pack.radius_ge z R
  have good : ∀ x ∈ D, Actor (Pack.radius z R) x := by
    intro x hx
    rcases List.mem_append.mp hx with ha | ha
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact (hF _ (F.get_mem i)).mono S
    · obtain rfl := List.mem_singleton.mp ha
      exact hT
  obtain ⟨R',C',d',F',hR',hC',hd',hF',finish⟩ := uniformize (hR.trans S)
    (by linarith : 1 ≤ 2*cost) good r (is.length + (1 + (2*is.length+1)))
  let δ := min (min d t) (min d' ((1/4) / cost))
  have δpos : 0 < δ := lt_min (lt_min hd ht) (lt_min hd' (by positivity))
  refine ⟨R',C',δ,F',hR',hC',δpos,hF',?_⟩
  intro ε he hε Y hy
  rcases he.eq_or_lt with h0 | hep
  · subst ε
    rw [hy.zero]
    exact Word.Fixed.one _ ((Small.one r R').mono le_rfl (by simp))

  · have hdε := le_min_iff.mp hε
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hdε.1
    obtain ⟨h₃,h₄⟩ := le_min_iff.mp hdε.2
    obtain ⟨y,b,hroot,hcap,hb,row⟩ := grow ε hep h₁ Y hy
    obtain ⟨v,hv⟩ := align_rows ε hep h₂ y b hcap hb
    have lim : cost * ε < 1/2 := by
      have lim' := (le_div_iff₀ cost_pos).mp h₄
      linarith
    apply finish ε he h₃
    rw [← hroot]
    exact hv.collapse is row hr hB he lim hl hl'.le R0 hs hq htrack

/-- Formula (3) implies Theorem 1 by actual finite products. -/
theorem Halves.fixedLocal (h : Halves E r) (hr : 1 ≤ r) : FixedLocal E r :=
  h.fixed.rows.fixedLocal hr

end Critical
