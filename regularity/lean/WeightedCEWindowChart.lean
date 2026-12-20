import WeightedCEWindowLadder

/-!
# From graded free rows and the pre-cutoff exponent calculation
to weighted contractions on all nested support levels

The exponent hypothesis is only for the explicit *uncorrected* formula
πU on ordinary field words, before the separated-support induction.
No homotopy identity is assumed for πU.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading ExteriorAlgebra

variable {M L : Type} [LieRing M] [LieAlgebra ℚ M] [LieRing L] [LieAlgebra ℚ L]
  {I O J : Submodule ℚ M} {P B : Submodule ℚ L}
  {n k : ℕ} {z : E M}

/-- The preliminary operator on the common ambient chart.  It need only
satisfy these properties on the supported subspace. -/
structure Preliminary (I O J : Submodule ℚ M) (B : Submodule ℚ L) where
  cutoff : L →ₗ[ℚ] M
  land : ∀ x, cutoff x ∈ J
  error : ∀ x y, err cutoff x y ∈ O
  mixed : ∀ x ∈ B, ∀ y, err cutoff x y = 0
  inner : ∀ x ∈ B, cutoff x ∈ I
  ordinary : M →ₗ[ℚ] L
  lie : LieOn ordinary I
  image : ∀ x ∈ I, ordinary x ∈ B
  agree : ∀ x ∈ I, cutoff (ordinary x) = x

namespace Preliminary
variable (Q : Preliminary I O J B) (U : E L →ₗ[ℚ] E L)

def raw := transport Q.ordinary U Q.cutoff

lemma raw_mem (hz : z ∈ W I (k+1))
    (h : ∀ u ∈ W B (k+1), U u ∈ marked B (k+1)) :
    Q.raw U z ∈ W J (k+2) := by
  have m := h _ (map_mem Q.ordinary Q.image hz)
  exact map_mem Q.cutoff (fun x _ => Q.land x) (marked_degree m)

lemma raw_residual (hz : z ∈ W I (k+1))
    (h : ∀ u ∈ W B (k+1), d (U u) + U (d u) = u ∧ U u ∈ marked B (k+1)) :
    residual d (Q.raw U) z ∈ filt I O (k+1) (k+1) := by
  obtain ⟨e,m⟩ := h _ (map_mem Q.ordinary Q.image hz)
  have a := defect_separated Q.cutoff Q.error Q.mixed Q.inner m
  have q := congrArg (ExteriorAlgebra.map Q.cutoff) e
  rw [map_add,map_comp_on Q.agree hz,Q.lie.chain hz] at q
  rw [defect_apply,eq_sub_of_add_eq q] at a
  rw [residual_apply,raw,transport_apply,transport_apply]
  have b := Submodule.neg_mem _ a
  rw [neg_sub,sub_right_comm] at b
  exact b

lemma raw_normalized (hz : z ∈ W I (k+1)) :
    residual d (overwrite 0 (Q.raw U) 0) z = residual d (Q.raw U) z := by
  rw [residual_apply,residual_apply,overwrite_off _ _ (W_mono le_top hz) (by omega)]
  cases k with
  | zero => rw [d_one_mem hz,map_zero,map_zero]
  | succ k =>
    rw [overwrite_off _ _ (d_mem stable_top (W_mono le_top hz)) (by omega)]

end Preliminary

variable {G : Grading M}

/-- All choices of free lifts use the same row families for all scales.
The pattern bound C may depend on the chosen lifts but not on the scale.
It is only required for the uncorrected finite formula in positive degrees. -/
structure WeightedModel (G : Grading M) (I O J : Submodule ℚ M) (n : ℕ)
    (L : ℤ → Type) [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)] where
  P : ∀ b, Submodule ℚ (L b)
  B : ∀ b, Submodule ℚ (L b)
  S : ∀ b, Semidirect (P b) (B b)
  row : Family S n
  chart : ∀ b, Preliminary I O J (B b)
  finite_formula : ∀ h : row.Choices, ∃ C : ℤ, 0 ≤ C ∧ ∀ b : ℤ, 1 ≤ b →
    ∀ k, 1 ≤ k → k ≤ n → Pattern G G b C k ((chart b).raw (row.total h b))

section Model
variable {X : ℤ → Type} [∀ b, LieRing (X b)] [∀ b, LieAlgebra ℚ (X b)]
  (Mdl : WeightedModel G I O J n X)
include Mdl

theorem WeightedModel.rough : Rough G I O J n := by
  let h := Mdl.row.chosen
  obtain ⟨C,hC,bound⟩ := Mdl.finite_formula h
  refine ⟨C+1,by omega,?_⟩
  intro b hb
  let U := Mdl.row.total h b
  let Q := Mdl.chart b
  have e (p : ℕ) (hp : p < n) (w) (hw : w ∈ W (Mdl.B b) (p+1)) :=
    Mdl.row.total_id h b hp hw
  refine ⟨overwrite 0 (Q.raw U) 0,overwrite_zero _,normalize_move ?_,?_,?_⟩
  · intro k hk hn z hz
    cases k with
    | zero => omega
    | succ p => exact Q.raw_mem U hz (fun w hw => (e p (by omega) _ hw).2)
  · refine Window.from_pattern hC (by omega) le_rfl (overwrite_zero _) ?_
    intro k hk hn xs hx
    have m := word_degree xs
    rw [hx] at m
    rw [overwrite_off _ _ m (by omega)]
    exact bound b hb k hk hn xs hx
  · intro k hk hn z hz
    cases k with
    | zero => omega
    | succ p =>
      rw [Q.raw_normalized U hz]
      exact Q.raw_residual U hz (e p (by omega))

end Model

inductive HasWeightedModel (G : Grading M) (I O J : Submodule ℚ M) (n : ℕ) : Prop
  | mk {X : ℤ → Type} [∀ b, LieRing (X b)] [∀ b, LieAlgebra ℚ (X b)]
      (Q : WeightedModel G I O J n X)

theorem weighted_chart {R : Type} [LinearOrder R] [DenselyOrdered R] {F : R → Submodule ℚ M}
    (input : ∀ s t, s < t → ∃ stop, s < stop ∧ ∃ O, Corridor G F stop t O ∧
      HasWeightedModel G (F s) O (F t) n) :
    ∀ s t, s < t → UniformLocal G (F s) (F t) n := by
  refine weighted_support_induction ?_
  intro s t h
  obtain ⟨stop,hs,O,c,⟨Q⟩⟩ := input s t h
  exact ⟨_,hs,_,c,Q.rough⟩

end
end HaefligerThurston.WeightedCE
