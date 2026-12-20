import WeightedCECap

/-!
# An additive precision bound

If the upper cutoff decreases by at least C*b, then the weighted
homotopy is well defined after projection to the target cutoff.
The reason is that an input slot killed in the source has a descendant
carrying its whole exponent, less at most C*b. This gives a chain
homotopy, including in high total weights, using a loss independent
of the requested precision.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

section Transfer
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {x : α → ℤ} {y : β → ℤ} {a b C N U : ℤ}

lemma Transfer.high (T : Transfer x y b C) (hb : 0 ≤ b) (h : U + b*C ≤ N)
    (hx : ∀ l, 0 ≤ x l) (i : α) (hi : N ≤ x i) : U ≤ y (T.send i) := by
  have e : x i ≤ gather T.send x (T.send i) :=
    Finset.single_le_sum (fun l _ => hx l)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,rfl⟩)
  have q := mul_le_mul_of_nonneg_left (T.lower (T.send i)) hb
  rw [mul_neg] at q
  rw [T.formula]
  omega

end Transfer

namespace Grading
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
variable {G : Grading L} {D : Grading M} {a b C N U : ℤ} {k : ℕ}
  {xs : List (Slot G)} {ys : List (Slot D)} {z : E L} {H : E L →ₗ[ℚ] E M}

lemma outputs_killed (ha : 0 ≤ a) (hb : 0 ≤ b) (h : U+b*C ≤ N)
    (hx : good a xs) (he : ∃ x ∈ xs, N ≤ x.wt) :
    outputs xs D b C ≤ LinearMap.ker (D.cut U) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨ys,_,⟨T⟩,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  apply cut_kills
  obtain ⟨i,hi⟩ := List.exists_mem_iff_get.mp he
  refine List.exists_mem_iff_get.mpr ⟨T.send i,?_⟩
  exact T.high hb h (fun l => ha.trans (good_weights.mp hx l)) i hi

/-- Projection to the target makes the homotopy independent of how
a positive chain was lifted past the upper source cutoff. -/
lemma pattern_descends (shape : Pattern G D b C k H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : U+b*C ≤ N) (hz : z ∈ G.pos a k) :
    D.cut U (H (G.cut N z)) = D.cut U (H z) := by
  refine pos_eq (D.cut U ∘ₗ H ∘ₗ G.cut N) (D.cut U ∘ₗ H) hz ?_
  intro t y hy
  refine part_eq _ _ hy ?_
  intro xs hx hk _
  simp only [LinearMap.comp_apply]
  by_cases e : ∀ x ∈ xs, x.wt < N
  · rw [cut_keeps e]
  · push Not at e
    rw [cut_kills e,map_zero,map_zero]
    exact (LinearMap.mem_ker.mp (outputs_killed ha hb h hx e (shape xs hk))).symm

namespace GradedMap
variable (F : GradedMap G D)

theorem additive_homotopy (hC : 0 ≤ C) (hb : 0 ≤ b) (hab : (C+1)*b ≤ a)
    (h : U+b*C ≤ N)
    (contract : ∀ x ∈ W (⊤ : Submodule ℚ L) k, d (H x) + H (d x) = F.chain x)
    (shape : Pattern G D b C k H)
    (prev : k = 1 ∨ Pattern G D b C (k-1) H)
    (hz : z ∈ G.band a N k) :
    D.cut U (H z) ∈ D.band b U (k+1) ∧
      D.bd U (D.cut U (H z)) + D.cut U (H (G.bd N z)) = D.cut U (F.chain z) := by
  have ha := (mul_nonneg (by omega : 0 ≤ C+1) hb).trans hab
  have z' := band_pos hz
  have w := pattern_pos shape hb hC hab z'
  have eq : D.cut U (H (G.bd N z)) = D.cut U (H (d z)) := by
    rcases prev with e|q
    · subst k
      rw [bd,LinearMap.comp_apply,d_one_mem (pos_degree z'),map_zero]
    · exact pattern_descends q ha hb h (d_pos ha z')
  refine ⟨Submodule.mem_map.mpr ⟨_,w,rfl⟩,?_⟩
  rw [bd,LinearMap.comp_apply,cut_d U hb w,eq,← map_add,contract _ (pos_degree z')]

theorem cap_additive (hC : 0 ≤ C) (hb : 0 ≤ b) (hab : (C+1)*b ≤ a)
    (h : U+b*C ≤ N)
    (contract : ∀ x ∈ W (⊤ : Submodule ℚ L) k, d (H x) + H (d x) = F.chain x)
    (shape : Pattern G D b C k H)
    (prev : k = 1 ∨ Pattern G D b C (k-1) H)
    (hz : z ∈ G.band a N k) (hc : G.bd N z = 0) :
    ∃ y ∈ D.band b U (k+1), D.bd U y = D.cut U (F.chain z) := by
  obtain ⟨m,e⟩ := F.additive_homotopy hC hb hab h contract shape prev hz
  rw [hc,map_zero,map_zero,add_zero] at e
  exact ⟨_,m,e⟩

/-- Either mechanism may be used at any stage. -/
theorem cap_combined (hC : 0 ≤ C) (hb : 0 ≤ b) (hab : (C+1)*b ≤ a)
    (h : min ((k : ℤ)*(U-1)+1) (U+b*C) ≤ N)
    (contract : ∀ x ∈ W (⊤ : Submodule ℚ L) k, d (H x) + H (d x) = F.chain x)
    (shape : Pattern G D b C k H)
    (prev : k = 1 ∨ Pattern G D b C (k-1) H)
    (hz : z ∈ G.band a N k) (hc : G.bd N z = 0) :
    ∃ y ∈ D.band b U (k+1), D.bd U y = D.cut U (F.chain z) := by
  rcases min_le_iff.mp h with hm|hm
  · exact F.cap_sharp hC hb hab (by omega) contract shape hz hc
  · exact F.cap_additive hC hb hab hm contract shape prev hz hc

end GradedMap
end Grading
end
end HaefligerThurston.WeightedCE
