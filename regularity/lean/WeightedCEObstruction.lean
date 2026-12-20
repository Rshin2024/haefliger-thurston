import WeightedCEAdditive

/-!
# The degree-two obstruction to omitting the cutoff loss

The central extension from U to U+b detects a pair whose bracket is
in weights [N,U+b). This is an actual obstruction to vanishing of the
homology map, even when the inputs have large lower bounds.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
variable {a b N U : ℤ} {x y : Slot G} {z : E L}

lemma pair_word (x y : Slot G) : word [x,y] = ι ℚ x.val * ι ℚ y.val := by simp [word]

lemma pair_d (x y : Slot G) : d (word [x,y]) = ι ℚ (br x y).val := by rw [pair_word,d_pair]; rfl

lemma pair_cut_d (U : ℤ) (h : U ≤ x.wt+y.wt) : G.bd U (word [x,y]) = 0 := by
  rw [bd,LinearMap.comp_apply,pair_d,cut_single,mask_pure,ite_eq_right (not_lt.mpr (show U ≤ (br x y).wt from h)),map_zero]

lemma pair_lift (U : ℤ) (hz : z ∈ G.pos b 2) :
    G.bd (U+b) (G.cut U z) = G.bd (U+b) z := by
  refine pos_eq (G.bd (U+b) ∘ₗ G.cut U) (G.bd (U+b)) hz ?_
  intro t w hw
  refine part_eq _ _ hw ?_
  intro xs h l _
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp l
  have x0 := h x (by simp)
  have y0 := h y (by simp)
  rw [LinearMap.comp_apply]
  by_cases e : x.wt < U ∧ y.wt < U
  · rw [cut_keeps (by simpa using e : ∀ v ∈ [x,y], v.wt < U)]
  · have q : ∃ v ∈ [x,y], U ≤ v.wt := by simp only [List.mem_cons,List.mem_nil_iff,or_false,
        exists_eq_or_imp,exists_eq_left]; omega
    rw [cut_kills q,map_zero,pair_cut_d (U+b) (by omega)]

/-- Over a target with lower bound b, every degree-two boundary still
has zero bracket after lifting the target cutoff from U to U+b. -/
theorem boundary_test (hb : 0 ≤ b) {w : E L} (hw : w ∈ G.band b U 3) :
    G.bd (U+b) (G.bd U w) = 0 := by
  change G.bd (U+b) (G.cut U (d w)) = 0
  have a := d_pos hb (band_pos hw)
  norm_num at a
  rw [pair_lift U a,bd,LinearMap.comp_apply,d_sq,map_zero]

theorem pair_obstruction (hb : 0 ≤ b) (hUN : U ≤ N)
    (hx : a ≤ x.wt) (hy : a ≤ y.wt) (lx : x.wt < U) (ly : y.wt < U)
    (high : N ≤ x.wt+y.wt) (low : x.wt+y.wt < U+b)
    (hne : ⁅x.val,y.val⁆ ≠ 0) :
    word [x,y] ∈ G.band a N 2 ∧ G.bd N (word [x,y]) = 0 ∧
    ¬∃ w ∈ G.band b U 3, G.bd U w = G.cut U (word [x,y]) := by
  have g : good a [x,y] := by simp [good,hx,hy]
  have q : ∀ v ∈ [x,y], v.wt < U := by simp [lx,ly]
  have wp := word_pos g
  simp only [List.length_cons,List.length_nil] at wp
  refine ⟨Submodule.mem_map.mpr ⟨word [x,y],wp,
    cut_keeps (fun v hv => lt_of_lt_of_le (q v hv) hUN)⟩,pair_cut_d N high,?_⟩
  rintro ⟨w,hw,he⟩
  have e := boundary_test hb hw
  rw [he,cut_keeps q,bd,LinearMap.comp_apply,pair_d,cut_single,mask_pure,
    ite_eq_left (show (br x y).wt < U+b from low),ExteriorAlgebra.ι_eq_zero_iff] at e
  exact hne e

end
end HaefligerThurston.WeightedCE.Grading
