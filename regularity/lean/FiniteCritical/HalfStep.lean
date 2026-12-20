import FiniteCritical.Spread
import FiniteCritical.LaunchDefs
import FiniteCritical.ExtendDefs
import FiniteCritical.Overlap
import FiniteCritical.FiniteWord

/-!
# The actual half-size reduction and the local fixed-word conclusion

The choice of constants is quantified before the witness. In particular,
the starting smallness bound may depend on the whole list of actors.
The uniform maximum-norm bound of the integral step cannot depend on
the scale of the desired Sobolev improvement.
-/

noncomputable section
namespace Critical

open Equiv MeasureTheory

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure] {r : ℕ}

omit [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X] in
lemma joinRatios {Y Z D : Perm X} {r m n : ℕ} {R B C ε : ℝ}
    {F G : List (Perm X)} (hR : 1 ≤ R) (he : 0 ≤ ε)
    (a : Word.Rep (Small r R (C*ε)) F m (Y * D⁻¹))
    (b : Word.Rep (Small r 1 (B*ε)) G n (D * Z⁻¹)) :
    Word.Rep (Small r (max R 4) (max C B * ε)) (F ++ G) (m+n) (Y * Z⁻¹) := by
  have h₁ := a.mono (Q:=Small r (max R 4) (max C B * ε)) (D:=F)
    (fun _ h => h.mono (le_max_left ..)
       (mul_le_mul_of_nonneg_right (le_max_left ..) he)) (fun _ h => h) le_rfl
  have h₂ := b.mono (Q:=Small r (max R 4) (max C B * ε)) (D:=G)
    (fun _ h => h.mono (hR.trans (le_max_left ..))
       (mul_le_mul_of_nonneg_right (le_max_right ..) he)) (fun _ h => h) le_rfl
  have k := h₁.mul_append h₂
  rwa [mul_assoc,inv_mul_cancel_left] at k

/-- This is precisely (3), with the permitted product represented by
an equality of actual permutations. -/
theorem halve (hr : 1 ≤ r) (low : Launch.Ready X μ r) (flat : Extend.Prepared μ r)
    (expand : Expansion μ r) : Halves X r := by
  obtain ⟨C₁,hC₁,launch⟩ := low
  obtain ⟨B,hB,prepare⟩ := flat C₁ hC₁
  obtain ⟨G,n,q,W,d₀,hq,hW,hd₀,hG,transport⟩ := expand.spread hr hB
  obtain ⟨δ,d₁,hδ,hd₁,split⟩ := prepare q hq
  obtain ⟨R,C,d₂,F,m,hR,hC,hd₂,hF,start⟩ := launch δ hδ
  obtain ⟨d₃,Z,hd₃,_,finish⟩ := Overlap.finish X r B W
  refine ⟨max R 4,max C Z,min (min d₀ d₁) (min d₂ d₃),F ++ G,m+(1+n),
    hR.trans (le_max_left ..),hC.trans (le_max_left ..),
    lt_min (lt_min hd₀ hd₁) (lt_min hd₂ hd₃),?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hF a ha).mono (le_max_left ..)
    · exact (hG a ha).mono (le_max_right ..)
  · intro ε he hd Y hy
    obtain ⟨e,e'⟩ := le_min_iff.mp hd
    obtain ⟨e₀,e₁⟩ := le_min_iff.mp e
    obtain ⟨e₂,e₃⟩ := le_min_iff.mp e'
    obtain ⟨D,hD,hs,first⟩ := start ε he e₂ Y hy
    obtain ⟨E,U,H,hE,hsub,hq',eq,hU,hH,hflat⟩ := split ε he e₁ D hD hs
    obtain ⟨Φ,hΦ,word⟩ := transport ε he.le e₀ E hE hsub hq' H hflat
    obtain ⟨second,last⟩ := finish ε he.le e₃ U H Φ G n hU hΦ hH word
    rw [← eq] at last
    exact ⟨_,second,joinRatios hR he.le first last⟩

theorem fixed_after_analysis (hr : 1 ≤ r) (low : Launch.Ready X μ r)
    (flat : Extend.Prepared μ r) (expand : Expansion μ r) :
    FixedLocal X r :=
  (halve hr low flat expand).fixedLocal hr

end Critical
