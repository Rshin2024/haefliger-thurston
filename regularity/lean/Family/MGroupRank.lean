import Family.MQGroup
import Family.MGroupCard
import Family.MStrong

/-!
# Independent classes in discrete integral and rational group homology

The same commuting pairs work in every intermediate subgroup. Rank is
bounded above by counting continuous maps and finite chains.
-/

noncomputable section
namespace HTFamily.M
open Cardinal Critical.Component

variable {d : ℕ} [NeZero d]

theorem simultaneous_tori (h : Many.IndependentFamily d) (S : Subgroup (D d))
    (h₀ : component (E d) (d+1) ≤ S) (hs : S ≤ compactGroup d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ε : ℝ) (F G : (ℕ → Bool) → S) (hc : ∀ b, F b * G b = G b * F b),
      0 < ε ∧ ε < δ ∧
      (∀ b, Critical.Small (d+1) 1 ε (F b).val ∧ Critical.Small (d+1) 1 ε (G b).val ∧
        ∀ x, (F b).val x = x ∨ (G b).val x = x) ∧
      LinearIndependent ℤ (fun b => torusClass (F b) (G b) (hc b)) ∧
      LinearIndependent ℚ (fun b => Many.torusClassQ (F b) (G b) (hc b)) := by
  let ε := min (δ/2) (1/2)
  have he : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have he' : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  obtain ⟨f,g,hf,hi⟩ := h ε he
  let F : (ℕ → Bool) → S := fun b => ⟨f b,h₀ (small_mem (Nat.succ_pos d) (hf b).1 he')⟩
  let G' : (ℕ → Bool) → S := fun b => ⟨g b,h₀ (small_mem (Nat.succ_pos d) (hf b).2.1 he')⟩
  have hc : ∀ b, F b * G' b = G' b * F b :=
    fun b => Subtype.ext (G.commuting (hf b).2.2)
  exact ⟨ε,F,G',hc,he,hlt,hf,Many.independent_torusClass hs F G' hc hi,
    Many.independent_torusClassQ hs F G' hc hi⟩

theorem ranks_of_family (h : Many.IndependentFamily d) (S : Subgroup (D d))
    (h₀ : component (E d) (d+1) ≤ S) (hs : S ≤ compactGroup d) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) 2) = 2 ^ ℵ₀ := by
  obtain ⟨_,F,G,hc,_,_,_,hi,hq⟩ := simultaneous_tori h S h₀ hs 1 zero_lt_one
  exact ⟨rank_continuum (R := ℤ) (group_homology_card ℤ hs)
      ⟨fun b => torusClass (F b) (G b) (hc b),hi⟩,
    rank_continuum (R := ℚ) (group_homology_card ℚ hs)
      ⟨fun b => Many.torusClassQ (F b) (G b) (hc b),hq⟩⟩

#print axioms ranks_of_family

end HTFamily.M
