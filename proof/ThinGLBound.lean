import ThinGLShear

/-!
# Pivot bounds after some columns have already been fixed

Subtract precisely the part of a column supported on the settled
coordinates. Its preimage still has the chosen coordinate one.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Rows
open Rapid Set

variable {I J : Type} [Fintype J] [DecidableEq J] {a : Weight I}
  {f : I → Operator J} {s : Finset J} {j k : J}

def Fixed (s : Finset J) (f : I → Operator J) :=
  ∀ i, ∀ j ∉ s, f i (unit j) = unit j

lemma Fixed.off (h : Fixed s f) (i : I) (x : Vec J) (hx : ∀ j ∈ s, x j = 0) : f i x = x := by
  rw [expand x,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ s
  · rw [hx k hk,zero_smul,map_zero]
  rw [map_smul,h i k hk]

lemma Fixed.shear (h : Fixed s f) (j : J) (L : I → Form J)
    (he : ∀ i, ∀ k ∉ s, L i (unit k) = 0) :
    Fixed s (fun i => (addRow j (L i)).comp (f i)) := by
  intro i k hk
  rw [LinearMap.comp_apply,h i k hk,addRow_apply,he i k hk,zero_smul,add_zero]

lemma Controlled.entry (h : Controlled a f) (j k : J) :
    Moderate a.val (fun i => |f i (unit j) k|) := by
  obtain ⟨c,hc,hf⟩ := h.upper
  apply moderate_smaller hc (fun _ => abs_nonneg _)
  intro i
  exact (Rows.entry _ _).trans (by simpa only [norm_unit,mul_one] using hf i (unit j))

lemma Fixed.remainder (h : Fixed s f) (i : I) (hj : j ∈ s) {m : ℝ}
    (hm : ∀ r ∈ s, |f i (unit j) r| ≤ m) :
    ∃ y, 1 ≤ ‖y‖ ∧ ‖f i y‖ ≤ m := by
  let r : Vec J := fun k => if k ∈ s then 0 else f i (unit j) k
  have hr : f i r = r := h.off _ _ (fun k hk => ite_eq_left hk)
  refine ⟨unit j-r,?_,?_⟩
  · simpa [r,hj] using entry (unit j-r) j
  rw [map_sub,hr]
  have hm' := (abs_nonneg _).trans (hm j hj)
  apply (pi_norm_le_iff_of_nonneg hm').mpr
  intro k
  rw [Pi.sub_apply,Real.norm_eq_abs]
  by_cases hk : k ∈ s
  · simpa [r,hk] using hm k hk
  simp [r,hk,hm']

structure Pivot (a : Weight I) (v : I → ℝ) : Prop where
  nonzero : ∀ i, v i ≠ 0
  inverse : Moderate a.val (fun i => |(v i)⁻¹|)

lemma pivot_bound {v : I → ℝ} (h : Controlled a f) (k : Fixed s f)
    (hj : j ∈ s) (he : ∀ i, ∀ r ∈ s, |f i (unit j) r| ≤ |v i|) :
    Pivot a v := by
  obtain ⟨d,hd,hf⟩ := h.lower
  have hm (i : I) : 1 ≤ d i * |v i| := by
    obtain ⟨y,hy,hz⟩ := k.remainder i hj (he i)
    exact (hy.trans (hf i y)).trans (mul_le_mul_of_nonneg_left hz (hd.1 i))
  have hn (i : I) : v i ≠ 0 := by
    intro hv
    have e := hm i
    rw [hv,abs_zero,mul_zero] at e
    exact one_pos.not_ge e
  refine ⟨hn,moderate_smaller hd (fun _ => abs_nonneg _) ?_⟩
  intro i
  change |(v i)⁻¹| ≤ d i
  rw [abs_inv,← one_div,div_le_iff₀ (abs_pos.mpr (hn i))]
  exact hm i

omit [DecidableEq J] in
lemma scalar_cost {v : I → ℝ} (h : Moderate a.val (fun i => |v i|)) (j : J) :
    Moderate a.val (fun i => ‖v i • coord j‖) := by
  apply moderate_smaller h (fun _ => norm_nonneg _)
  intro i
  change ‖v i • coord j‖ ≤ |v i|
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (coord_norm j)

end HaefligerThurston.ThinArray.Internal.Rows
