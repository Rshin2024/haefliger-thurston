import WeightedCECurrent

/-!
# Elimination of high degree-two classes in a supported chart

Use the literal quotient of exterior chains by projected boundaries
in degree two. A cut-off current family is sufficient, because the
Casimir proof needs at most one unrestricted entry in each triple.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}

def boundaries (G : Grading L) (q U : ℕ) : Submodule ℚ (E L) :=
  (G.band q U 3).map (G.bd U)

abbrev Classes (G : Grading L) (q U : ℕ) := E L ⧸ G.boundaries q U

def classOf (G : Grading L) (q U : ℕ) : E L →ₗ[ℚ] Classes G q U :=
  (G.boundaries q U).mkQ ∘ₗ G.cut U

lemma classOf_zero {q U : ℕ} {z : E L} : G.classOf q U z = 0 ↔ G.cut U z ∈ G.boundaries q U := by
  rw [classOf,LinearMap.comp_apply,← LinearMap.mem_ker,Submodule.ker_mkQ]

lemma d_classOf (q U : ℕ) {w : E L} (h : w ∈ G.pos q 3) : G.classOf q U (d w) = 0 := by
  apply classOf_zero.mpr
  exact Submodule.mem_map.mpr ⟨_,Submodule.mem_map.mpr ⟨_,h,rfl⟩,
    cut_d U (by omega : 0 ≤ (q : ℤ)) h⟩

lemma d_triple (p x y : L) :
    d (ExteriorAlgebra.ι ℚ p * (ExteriorAlgebra.ι ℚ x * ExteriorAlgebra.ι ℚ y)) =
      ExteriorAlgebra.ι ℚ ⁅p,x⁆ * ExteriorAlgebra.ι ℚ y + ExteriorAlgebra.ι ℚ x * ExteriorAlgebra.ι ℚ ⁅p,y⁆ - ExteriorAlgebra.ι ℚ p * ExteriorAlgebra.ι ℚ ⁅x,y⁆ := by
  rw [d_cons,act_cons,act_single,d_pair]

namespace Current

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
   {C : Chart ι A} {S : Submodule ℚ (ι → A)}
   (V : Current G (vfBracket C) S) (q U : ℕ)

def pairing (a b : ℕ) : Pairing ι A (Classes G q U) :=
  LinearMap.mk₂ ℚ (fun X Y => G.classOf q U (ExteriorAlgebra.ι ℚ (V.T a X) * ExteriorAlgebra.ι ℚ (V.T b Y)))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

lemma pairing_apply (a b : ℕ) (X Y : ι → A) :
    V.pairing q U a b X Y = G.classOf q U (ExteriorAlgebra.ι ℚ (V.T a X) * ExteriorAlgebra.ι ℚ (V.T b Y)) := rfl

lemma restricted : RestrictedLaw C S (V.pairing q U) q := by
  intro a b c ha hb hc P X Y hX hY
  have hh : good (q : ℤ) [V.atWt a P,V.atWt b X,V.atWt c Y] := by
    simp [good,atWt,ha,hb,hc]
  have w := word_pos hh
  simp only [List.length_cons,List.length_nil,word,mul_one] at w
  have e := d_classOf q U w
  change G.classOf q U (d (ExteriorAlgebra.ι ℚ (V.T a P) * (ExteriorAlgebra.ι ℚ (V.T b X) * ExteriorAlgebra.ι ℚ (V.T c Y)))) = 0 at e
  rw [d_triple,V.mixed _ _ _ _ hX,V.mixed _ _ _ _ hY,V.mixed _ _ _ _ hY,
    map_sub,map_add,sub_eq_zero] at e
  exact e

lemma killed_left {a b : ℕ} (ha : U ≤ a) (X Y : ι → A) :
    V.pairing q U a b X Y = 0 := by
  rw [pairing_apply,classOf,LinearMap.comp_apply,cut_mul,cut_single]
  have e : G.mask U (V.T a X) = 0 := by
    have h := mask_pure U (V.atWt a X)
    rw [ite_eq_right (by change ¬ (a : ℤ) < U; omega)] at h
    exact h
  rw [e,map_zero,zero_mul,map_zero]

theorem high_pair [Nontrivial ι] (s : Supported C S)
    {a b : ℕ} (ha : 4*q ≤ a) (hb : q ≤ b) (h : U+q ≤ a+b)
    {X Y : ι → A} (hx : X ∈ S) (hy : Y ∈ S) :
    G.cut U (ExteriorAlgebra.ι ℚ (V.T a X) * ExteriorAlgebra.ι ℚ (V.T b Y)) ∈ G.boundaries q U := by
  have e := (V.restricted q U).transfer s (b-q) a q ha le_rfl hx hy
  rw [Nat.add_sub_of_le hb,V.killed_left q U (by omega)] at e
  exact classOf_zero.mp e.symm

end Current

end
end HaefligerThurston.WeightedCE.Grading
