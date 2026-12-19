import FactorPartitions
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Sharp top-order chain rule for smooth maps

The exact Faà di Bruno sum is split into its two distinguished terms
and a remainder of strictly lower derivative orders. Every summand of
the latter satisfies the interpolation budget in FactorPartitions.
-/

noncomputable section
namespace HaefligerThurston.Factor.Partitions
open OrderedFinpartition
open scoped ContDiff

variable {r : ℕ} {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def term (g : Y → Z) (f : X → Y) (x : X) (v : Fin r → X)
    (c : OrderedFinpartition r) :=
  iteratedFDeriv ℝ c.length g (f x) (fun i =>
    iteratedFDeriv ℝ (c.partSize i) f x (v ∘ c.emb i))

lemma extreme_outer (g : Y → Z) (f : X → Y) (x : X) (v : Fin r → X) :
    term g f x v (atomic r) =
      iteratedFDeriv ℝ r g (f x) (fun i => fderiv ℝ f x (v i)) := by
  change iteratedFDeriv ℝ r g (f x)
    (fun i => iteratedFDeriv ℝ 1 f x (fun _ => v i)) = _
  simp_rw [iteratedFDeriv_one_apply]

lemma extreme_inner (hr : 0 < r) (g : Y → Z) (f : X → Y) (x : X) (v : Fin r → X) :
    term g f x v (whole r hr) = fderiv ℝ g (f x) (iteratedFDeriv ℝ r f x v) := by
  change iteratedFDeriv ℝ 1 g (f x) (fun _ => iteratedFDeriv ℝ r f x v) = _
  exact iteratedFDeriv_one_apply _

theorem chain (hr : 1 < r) {g : Y → Z} {f : X → Y} (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) (x : X) (v : Fin r → X) :
    iteratedFDeriv ℝ r (g ∘ f) x v =
      iteratedFDeriv ℝ r g (f x) (fun i => fderiv ℝ f x (v i)) +
      fderiv ℝ g (f x) (iteratedFDeriv ℝ r f x v) +
      ∑ c ∈ middle hr, term g f x v c := by
  have hsep : whole r (by omega) ≠ atomic r := by
    intro he
    have hl := congrArg OrderedFinpartition.length he
    change 1 = r at hl
    omega
  have ha := Finset.add_sum_erase (Finset.univ : Finset (OrderedFinpartition r))
    (term g f x v) (Finset.mem_univ (atomic r))
  have hb := Finset.add_sum_erase (Finset.univ.erase (atomic r)) (term g f x v)
    (Finset.mem_erase.mpr ⟨hsep,Finset.mem_univ _⟩)
  rw [← hb,← add_assoc,extreme_outer,extreme_inner] at ha
  rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt (by simp),
    FormalMultilinearSeries.taylorComp, sum_apply]
  exact ha.symm

/-- Factors of order one from the inner map are absorbed in B, leaving
exactly the active inner indices and the outer derivative. -/
def factor (g : Y → Z) (f : X → Y) (x : X) (v : Fin r → X)
    (c : OrderedFinpartition r) : Option (Active c) → ℝ
  | none => ‖iteratedFDeriv ℝ c.length g (f x)‖
  | some i => ‖iteratedFDeriv ℝ (c.partSize i.val) f x (v ∘ c.emb i.val)‖

lemma term_le (g : Y → Z) (f : X → Y) (x : X) (v : Fin r → X)
    (c : OrderedFinpartition r) {B : ℝ} (hB : 1 ≤ B)
    (h1 : ∀ i, ‖fderiv ℝ f x (v i)‖ ≤ B) :
    ‖term g f x v c‖ ≤ B^c.length * ∏ i, factor g f x v c i := by
  let u := fun i => ‖iteratedFDeriv ℝ (c.partSize i) f x (v ∘ c.emb i)‖
  have hh := Fintype.prod_subtype_mul_prod_subtype (fun i => 1 < c.partSize i) u
  have hb : ∏ i : {i // ¬ 1 < c.partSize i}, u i.val ≤ B^c.length := by
    have hle (i : {i // ¬ 1 < c.partSize i}) : u i.val ≤ B := by
      have hp := c.partSize_pos i.val
      have hh := i.property
      have he : c.partSize i.val = 1 := by omega
      have haux (n : ℕ) (e : Fin n → Fin r) (hn : n = 1) :
          ‖iteratedFDeriv ℝ n f x (v ∘ e)‖ ≤ B := by
        subst n
        rw [iteratedFDeriv_one_apply]
        exact h1 _
      exact haux _ _ he
    apply le_trans (Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => show 0 ≤ u i.val from norm_nonneg _) (fun i _ => hle i))
    rw [Finset.prod_const,Finset.card_univ]
    apply pow_le_pow_right₀ hB
    simpa using Fintype.card_le_of_injective _ (Subtype.val_injective
      (p := fun i => ¬ 1 < c.partSize i))
  apply ((iteratedFDeriv ℝ c.length g (f x)).le_opNorm
    (fun i => iteratedFDeriv ℝ (c.partSize i) f x (v ∘ c.emb i))).trans
  change ‖iteratedFDeriv ℝ c.length g (f x)‖ * ∏ i, u i ≤ _
  rw [← hh, Fintype.prod_option]
  change _ ≤ B^c.length * (‖iteratedFDeriv ℝ c.length g (f x)‖ * ∏ i : Active c, u i.val)
  rw [mul_comm (B^c.length),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) (norm_nonneg _)

end HaefligerThurston.Factor.Partitions
