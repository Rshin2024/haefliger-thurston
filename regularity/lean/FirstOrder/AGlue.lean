import FirstOrder.AScale
import FirstOrder.LGlue

/-! # Jointly differentiable displacements for a row of disjoint scaled charts -/

noncomputable section
namespace HTFirst.A
open FiniteTransport Filter Metric

variable {n k : ℕ} {I T : Type}

/-- The cofinite conditions on all slots restrict to the active slots in one row.
Both the joint derivative and the value tend to zero on that restricted family. -/
private theorem glued_of_scaled (L : Place n I T) (x : Arr n (I × T) k) (i : I)
    (hs : ∀ t, L.active i t → ∃ F,
      Scaled (L.P (i,t)) (x.val (i,t)) (L.c i t) (L.l i t) (L.hl i t) F) :
    ∃ F, Glued L x i F := by
  let J := {t : T // L.active i t}
  choose f hf using fun t : J => hs t.val t.property
  let S : J → Set (Joint n k) := fun t => Prod.snd ⁻¹' L.ball i t.val
  have closed (t : J) : IsClosed (S t) :=
    isClosed_closedBall.preimage continuous_snd
  have disj : Pairwise (fun t u => Disjoint (S t) (S u)) := by
    intro t u htu
    have h := L.sep i (show t.val ≠ u.val from fun e => htu (Subtype.ext e))
      t.property u.property
    exact Set.disjoint_left.mpr fun _ ht hu => Set.disjoint_left.mp h ht hu
  have off (t : J) (z : Joint n k) (hz : z ∉ S t) : f t z = 0 :=
    (hf t).off z hz
  have hrow : Tendsto (fun t : J => (i,t.val)) cofinite cofinite := by
    apply Function.Injective.tendsto_cofinite
    exact fun _ _ e => Subtype.ext (congrArg Prod.snd e)
  have small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in cofinite,
      ∀ z, ‖f t z‖ ≤ ε ∧ ‖fderiv ℝ (f t) z‖ ≤ ε := by
    filter_upwards [hrow.eventually (L.small (ε/2) (half_pos hε)),
      hrow.eventually (x.property (ε/2) (half_pos hε))] with t ht hb
    have hm := ht t.property
    intro z
    exact ⟨((hf t).bound z).trans (hm.trans (half_le_self hε.le)),
      ((hf t).deriv (ε/2) hb z).trans
        ((add_le_add hm (le_refl (ε/2))).trans_eq (add_halves ε))⟩
  obtain ⟨hc, hactive, hzero⟩ :=
    Local.gluing f S closed disj (fun t => (hf t).smooth) off small
  refine ⟨Local.glue f, hc, ?_, ?_, ?_⟩
  · intro t ht a b y hy
    let j : J := ⟨t,ht⟩
    exact (hactive j ((a.val,b.val),y) hy).1.trans ((hf j).value a b y)
  · intro z hz
    exact (hzero z (fun j => hz j.val j.property)).1
  · intro ε hε hb z v
    by_cases h : ∃ j, z ∈ S j
    · obtain ⟨j,hj⟩ := h
      rw [(hactive j z hj).2]
      exact (hf j).spatial ε (hb j.val) z v
    · rw [(hzero z (not_exists.mp h)).2]
      change ‖(0 : E n)‖ ≤ _
      rw [norm_zero]
      exact mul_nonneg hε (norm_nonneg _)

/-- Glue the active retimed charts in a row. The construction also covers
an empty row and gives zero derivative at accumulation points off the carriers. -/
theorem glued (L : Place n I T) (x : Arr n (I × T) k)
    (hf : ∀ z, Fit (L.P z) (x.val z)) (i : I) : ∃ F, Glued L x i F :=
  glued_of_scaled L x i fun t _ =>
    scaled (hf (i,t)) (L.c i t) (L.l i t) (L.hl i t)

end HTFirst.A
