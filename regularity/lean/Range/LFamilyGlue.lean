import Range.GBase
import Mathlib.Tactic.Linarith

/-! # Patching inverses in the parameter

Normalize finitely many continuous tent functions. Each nonzero contribution
recovers the same point on a common open neighborhood of the compact set.
-/

noncomputable section
namespace HTRange.Local

open FiniteTransport Critical.Component Metric Set

variable {T : Type} [MetricSpace T] {r n : ℕ}

private theorem jets_sum {I : Type} (s : Finset I) (f : I → T → E n → E n)
    (h : ∀ i, Jets r (f i)) : Jets r (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Jets.const contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- Compatible local left inverses can be added with parameter-only weights.
The resulting family works on one open source neighborhood for all t. -/
theorem glue_left [CompactSpace T] {K : Set (E n)} (F : ChartOn r T K)
    (h : ∀ a : T, ∃ (G : T → E n → E n) (V : Set (E n)) (δ : ℝ),
      Jets r G ∧ IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧
        ∀ t, dist t a < δ → ∀ x ∈ V, G t (F.f t x) = x) :
    ∃ (G : T → E n → E n) (U : Set (E n)), Jets r G ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ t x, x ∈ U → G t (F.f t x) = x := by
  classical
  choose G V δ hG hV hK hδ he using h
  have cover : (Set.univ : Set T) ⊆ ⋃ a : T, ball a (δ a) :=
    fun t _ => Set.mem_iUnion.mpr ⟨t,mem_ball_self (hδ t)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun _ => isOpen_ball) cover
  let w := fun a t : T => max 0 (δ a - dist t a)
  have hw (a : T) : Continuous (w a) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  let total := fun t => ∑ a ∈ s, w a t
  have ht : Continuous total := continuous_finsetSum _ fun a _ => hw a
  have hp (t : T) : 0 < total t := by
    obtain ⟨a,ha,hat⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
    have pos : 0 < w a t := lt_max_of_lt_right (sub_pos.mpr (mem_ball.mp hat))
    exact pos.trans_le (Finset.single_le_sum (f:=fun i => w i t)
      (fun _ _ => le_max_left _ _) ha)
  let U := ⋂ a ∈ s, V a
  let Y := fun t => ∑ a ∈ s, w a t • G a t
  have hY : Jets r Y := jets_sum s (fun a t => w a t • G a t)
    (fun a => (hG a).smul (hw a))
  refine ⟨fun t => (total t)⁻¹ • Y t,U,hY.smul (ht.inv₀ (fun t => (hp t).ne')),
    isOpen_biInter_finset (fun a _ => hV a),?_,?_⟩
  · exact fun _ hx => Set.mem_iInter₂.mpr fun a _ => hK a hx
  intro t x hx
  have hsum : Y t (F.f t x) = total t • x := by
    unfold Y total
    rw [Finset.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Pi.smul_apply]
    by_cases e : dist t a < δ a
    · rw [he a t e x (Set.mem_iInter₂.mp hx a ha)]
    · have hw0 : w a t = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt e))
      rw [hw0,zero_smul,zero_smul]
  change (total t)⁻¹ • Y t (F.f t x) = x
  rw [hsum,inv_smul_smul₀ (hp t).ne']

end HTRange.Local
