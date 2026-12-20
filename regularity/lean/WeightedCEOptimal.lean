import WeightedCEHigh

/-!
# Sharp degree-two comparison in a coordinate chart

A weighted contraction fills the low total weights. The supported
Casimir calculation kills every high word as soon as its total weight
is at least U+q. The central extension obstruction proves the converse
when a nonzero bracket survives in weight N before truncation.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {G : Grading L} {D : Grading M}
  {J A : Type} [Fintype J] [DecidableEq J] [CommRing A] [Algebra ℚ A]
  {C : Chart J A} {S : Submodule ℚ (J → A)}
  {a q N U : ℕ} {t : ℤ} {z : E L}

namespace GradedMap

/-- The positive source generators can be expressed by a supported
field in the target chart at the same weight. -/
def Covered (F : GradedMap G D) (V : Current D (vfBracket C) S) (a : ℕ) : Prop :=
  ∀ x : Slot G, (a : ℤ) ≤ x.wt → ∃ X ∈ S, F.f x.val = V.T x.wt.toNat X

variable [Nontrivial J] (F : GradedMap G D) {V : Current D (vfBracket C) S}

lemma high_class (s : Supported C S) (cover : F.Covered V a)
    (ha : 4*q ≤ a) (ht : (U : ℤ) + q ≤ t) (hz : z ∈ G.part a 2 t) :
    D.classOf q U (F.chain z) = 0 := by
  refine part_eq (D.classOf q U ∘ₗ F.chain) 0 hz ?_
  intro xs h l e
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp l
  simp only [mass_cons,mass_nil,add_zero] at e
  have hx := h x (by simp)
  have hy := h y (by simp)
  obtain ⟨X,hX,ex⟩ := cover x hx
  obtain ⟨Y,hY,ey⟩ := cover y hy
  change D.classOf q U (ExteriorAlgebra.map F.f (word [x,y])) = 0
  rw [pair_word,map_mul,map_apply_ι,map_apply_ι,ex,ey,classOf_zero]
  exact V.high_pair q U s (by omega) (by omega) (by omega) hX hY

theorem cap_two {H : E L →ₗ[ℚ] E M} {K : ℤ} (s : Supported C S) (cover : F.Covered V a)
    (hK : 0 ≤ K) (hab : (K+1)*q ≤ (a : ℤ)) (ha : 4*q ≤ a) (hN : U+q ≤ N)
    (contract : ∀ x ∈ W (⊤ : Submodule ℚ L) 2, d (H x) + H (d x) = F.chain x)
    (shape : Pattern G D q K 2 H) (hz : z ∈ G.band a N 2) (hc : G.bd N z = 0) :
    ∃ y ∈ D.band q U 3, D.bd U y = D.cut U (F.chain z) := by
  have z' := band_pos hz
  have eq : D.classOf q U (F.chain z) = D.classOf q U (F.chain (G.low N z)) := by
    refine pos_eq (D.classOf q U ∘ₗ F.chain) (D.classOf q U ∘ₗ F.chain ∘ₗ G.low N) z' ?_
    intro t w hw
    simp only [LinearMap.comp_apply,low_part N hw]
    split
    · rfl
    · rw [map_zero,map_zero,F.high_class s cover ha (by omega) hw]
  have m := low_pos N z'
  have y := pattern_pos shape (by omega : 0 ≤ (q : ℤ)) hK hab m
  have e := contract _ (pos_degree m)
  rw [lift_low (by omega) z' hc,map_zero,add_zero] at e
  rw [← e,d_classOf q U y] at eq
  exact Submodule.mem_map.mp (classOf_zero.mp eq)

end GradedMap

/-- With a common width W of the exponent interval, the homotopy
survives every stage whose lower degree decreases by the required
factor. The upper precision loss then telescopes. -/
theorem GradedMap.fixed_width (F : GradedMap G D) {r b K W : ℤ} {k : ℕ} {H : E L →ₗ[ℚ] E M}
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hr : (K+1)*b ≤ r)
    (contract : ∀ x ∈ WeightedCE.W (⊤ : Submodule ℚ L) k, d (H x) + H (d x) = F.chain x)
    (shape : Pattern G D b K k H)
    (prev : k = 1 ∨ Pattern G D b K (k-1) H)
    (hz : z ∈ G.band r (r+W) k) :
    D.cut (b+W) (H z) ∈ D.band b (b+W) (k+1) ∧
    D.bd (b+W) (D.cut (b+W) (H z)) + D.cut (b+W) (H (G.bd (r+W) z)) =
      D.cut (b+W) (F.chain z) := by
  refine F.additive_homotopy hK hb hr ?_ contract shape prev hz
  rw [add_mul,one_mul,mul_comm K b] at hr
  omega

end
end HaefligerThurston.WeightedCE.Grading
