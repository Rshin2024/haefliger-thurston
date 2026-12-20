import ThinArrayCost

/-!
# Finite Boolean operations on the positive compact support conditions

Use the product of two cutoffs for an intersection and the sum minus
the product for a union. The larger bound on their derivative costs
is absorbed at the same witness.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Region
open Filter Real

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I}
  {U V : Region a E}

lemma Cuttable.bounded (h : U.Cuttable) (w : Witness a) {R : ℝ} (hr : 0 ≤ R) :
    ∀ᶠ i in cofinite, ∃ L : ℝ, ∀ z ∈ U.zone w R i, ‖z‖ ≤ L := by
  obtain ⟨_,_,_,_,H⟩ := h w R hr
  filter_upwards [H] with i hi
  obtain ⟨L,hL⟩ := hi.2.2
  refine ⟨L,fun z hz => hL z ?_⟩
  by_contra hn
  exact one_ne_zero ((hi.1 z hz).symm.trans (hi.2.1 z hn))

theorem Cuttable.inter (h : U.Cuttable) (k : V.Cuttable) : (U.inter V).Cuttable := by
  intro w R hr
  obtain ⟨S,c,hs,hc,hS⟩ := h w R hr
  obtain ⟨T,d,ht,hd,hT⟩ := k w R hr
  have he : 0 ≤ max S T := hs.trans (le_max_left ..)
  refine ⟨max S T,_,he,hc.mul hd,?_⟩
  filter_upwards [hS,hT,h.bounded w he] with i hi hj hl
  obtain ⟨L,hL⟩ := hl
  refine ⟨?_,?_,L,fun z hz => hL _ hz.1⟩
  · intro z hz
    rw [Pi.mul_apply,hi.1 z hz.1,hj.1 z hz.2,one_mul]
  · intro z hz
    rw [Pi.mul_apply]
    by_cases h₁ : z ∈ U.zone w S i
    · have h₂ : z ∉ V.zone w T i :=
        fun e => hz ⟨U.grow le_rfl hs (le_max_left ..) _ h₁,V.grow le_rfl ht (le_max_right ..) _ e⟩
      rw [hj.2.1 _ h₂,mul_zero]
    · rw [hi.2.1 _ h₁,zero_mul]

theorem Cuttable.union (h : U.Cuttable) (k : V.Cuttable) : (U.union V).Cuttable := by
  intro w R hr
  obtain ⟨S,c,hs,hc,hS⟩ := h w R hr
  obtain ⟨T,d,ht,hd,hT⟩ := k w R hr
  have he : 0 ≤ max S T := hs.trans (le_max_left ..)
  refine ⟨max S T,_,he,(hc.add hd).add (hc.mul hd).neg,?_⟩
  filter_upwards [hS,hT,h.bounded w he,k.bounded w he] with i hi hj hl hm
  obtain ⟨L,hL⟩ := hl
  obtain ⟨M,hM⟩ := hm
  refine ⟨?_,?_,max L M,?_⟩
  · intro z hz
    simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply]
    rcases hz with a|b
    · rw [hi.1 _ a,one_mul];ring
    · rw [hj.1 _ b,mul_one];ring
  · intro z hz
    have h₁ : z ∉ U.zone w S i := fun e => hz (.inl (U.grow le_rfl hs (le_max_left ..) _ e))
    have h₂ : z ∉ V.zone w T i := fun e => hz (.inr (V.grow le_rfl ht (le_max_right ..) _ e))
    simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply,hi.2.1 _ h₁,hj.2.1 _ h₂]
    ring
  · intro z hz
    rcases hz with l|m
    · exact (hL z l).trans (le_max_left ..)
    · exact (hM z m).trans (le_max_right ..)

theorem Cuttable.distribute [FiniteDimensional ℝ E]
    {W : Region a E} (h : U.Cuttable) (k : V.Cuttable) :
    U.mark ⊓ (V.mark ⊔ W.mark) = (U.mark ⊓ V.mark) ⊔ (U.mark ⊓ W.mark) := by
  rw [← k.mark_union,← mark_inter,← mark_inter,← mark_inter,← (h.inter k).mark_union]
  have e : U.inter (V.union W) = (U.inter V).union (U.inter W) := by
    cases U
    cases V
    cases W
    simp only [Region.inter,Region.union,Set.inter_union_distrib_left]
  rw [e]

end HaefligerThurston.ThinArray.Region
