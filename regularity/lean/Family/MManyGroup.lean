import Disproof.AManyLinear
import Family.MRelation
import Family.MManyDefs
import Family.GSmall

/-! Independent commuting pairs give independent classes in integral group
homology, also for any subgroup containing the compact isotopy component. -/
noncomputable section
namespace HTFamily.Many
open M Critical.Component

variable {d : ℕ}

theorem independent_torusClass {S : Subgroup (D d)} (hs : S ≤ compactGroup d)
    (F G : Branch → S) (hc : ∀ b, F b * G b = G b * F b)
    (hi : Independent (fun b => (F b).val) (fun b => (G b).val)) :
    LinearIndependent ℤ (fun b => torusClass (F b) (G b) (hc b)) := by
  rw [show (groupHomology (coeffs S) 2).isModule = AddCommGroup.toIntModule (PlanarH₂ S) from
    Subsingleton.elim _ _]
  refine HTNegative.Many.independent (V := PlanarH₂ S)
    (fun b => torusClass (F b) (G b) (hc b)) ?_
  intro l t ht z i hz hzero
  obtain ⟨k, w, C, a, b, c, hctrl, he⟩ := sum_certificate hs
    (fun j => F (t j)) (fun j => G (t j)) (fun j => hc (t j)) Finset.univ z hzero
  exact hi l t ht z i hz k w C ⟨a, b, c, hctrl, he⟩

variable [NeZero d]

/-- The independent tori can be represented within any positive tolerance. -/
theorem many_subgroup (h : IndependentFamily d) (S : Subgroup (D d))
    (h₀ : component (E d) (d+1) ≤ S) (hs : S ≤ compactGroup d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (F G : Branch → S) (hc : ∀ b, F b * G b = G b * F b),
      (∀ b, Critical.Small (d+1) 1 δ (F b).val ∧ Critical.Small (d+1) 1 δ (G b).val ∧
        ∀ x, (F b).val x = x ∨ (G b).val x = x) ∧
      LinearIndependent ℤ (fun b => torusClass (F b) (G b) (hc b)) := by
  let ε := min δ (1/2)
  have he : 0 < ε := lt_min hδ (by norm_num)
  have he' : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨f, g, hf, hi⟩ := h ε he
  let F : Branch → S := fun b => ⟨f b, h₀ (small_mem (Nat.succ_pos d) (hf b).1 he')⟩
  let G' : Branch → S := fun b => ⟨g b, h₀ (small_mem (Nat.succ_pos d) (hf b).2.1 he')⟩
  have hc : ∀ b, F b * G' b = G' b * F b :=
    fun b => Subtype.ext (G.commuting (hf b).2.2)
  exact ⟨F, G', hc, fun b => ⟨(hf b).1.mono le_rfl (min_le_left _ _),
    (hf b).2.1.mono le_rfl (min_le_left _ _), (hf b).2.2⟩,
    independent_torusClass hs F G' hc hi⟩

theorem many_group (h : IndependentFamily d) :
    ∃ v : Branch → PlanarH₂ (compactGroup d), LinearIndependent ℤ v := by
  obtain ⟨F, G, hc, _, hi⟩ := many_subgroup h (compactGroup d) component_le le_rfl 1 zero_lt_one
  exact ⟨fun b => torusClass (F b) (G b) (hc b), hi⟩

theorem many_component (h : IndependentFamily d) :
    ∃ v : Branch → PlanarH₂ (component (E d) (d+1)), LinearIndependent ℤ v := by
  obtain ⟨F, G, hc, _, hi⟩ :=
    many_subgroup h (component (E d) (d+1)) le_rfl component_le 1 zero_lt_one
  exact ⟨fun b => torusClass (F b) (G b) (hc b), hi⟩

end HTFamily.Many
