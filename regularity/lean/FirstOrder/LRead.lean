import FirstOrder.LFit
import FirstOrder.LPrismBase
import FirstOrder.APackedDef

/-!
# Locating the support of a copied row

The two placements may use different outer balls and may have idle
entries at different indices. Every moved point lies on a chart applied
to an input of norm at most the original budget.
-/
noncomputable section
namespace HTFirst.Local
open FiniteTransport Metric

variable {n k : ℕ} {I J T T' : Type}

structure Reads (L : A.Place n I T) (h : I × T → Option J) (Q : J → ℝ)
    (x : Arr n J k) (v : Arr n I k) : Prop where
  chart : ∀ i t u, L.active i t → h (i,t) = some u → ∀ a b y, ‖y‖ ≤ Q u →
    (v.val i).val a b (L.chart i t y) =
      L.chart i t ((x.val u).val (A.rho a) (A.rho b) y)
  moved : ∀ i a b y, (v.val i).val a b y ≠ y →
    ∃ t u, L.active i t ∧ h (i,t) = some u ∧
      ∃ z, ‖z‖ ≤ Q u ∧ y = L.chart i t z

variable {Q : J → ℝ} {L : A.Place n I T} {h : I × T → Option J}
    {x : Arr n J k} {v : Arr n I k}

lemma chart_inside (i : I) (t : T) (y : E n) (hy : ‖y‖ ≤ L.P (i,t)) :
    L.chart i t y ∈ L.ball i t := by
  change L.c i t + L.l i t • y ∈ closedBall (L.c i t) (L.l i t * L.P (i,t))
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (L.hl i t).le]
  exact mul_le_mul_of_nonneg_left hy (L.hl i t).le

theorem reads_of_pack (hf : ∀ u, (h ⁻¹' {some u}).Finite)
    (size : ∀ i t u, h (i,t) = some u → Q u ≤ L.P (i,t))
    (hx : ∀ u, A.Fit (Q u) (x.val u))
    (hv : A.Packs L ((copySome n h hf).f x) v) : Reads L h Q x v := by
  constructor
  · intro i t u ht hu a b y hy
    have e : (((copySome n h hf).f x).val (i,t)) = x.val u := by
      change (h (i,t)).elim (idle n k) x.val = x.val u
      rw [hu]
      rfl
    rw [hv.onBall i t ht a b _ (chart_inside i t y (hy.trans (size i t u hu))),
      e,Equiv.symm_apply_apply]
  intro i a b y hm
  by_cases he : ∃ t, L.active i t ∧ y ∈ L.ball i t
  · obtain ⟨t,ht,hy⟩ := he
    rw [hv.onBall i t ht a b y hy] at hm
    change L.chart i t (((h (i,t)).elim (idle n k) x.val).val
      (A.rho a) (A.rho b) ((L.chart i t).symm y)) ≠ y at hm
    cases hu : h (i,t) with
    | none =>
      rw [hu] at hm
      exact (hm ((L.chart i t).apply_symm_apply y)).elim
    | some u =>
      rw [hu] at hm
      refine ⟨t,u,ht,hu,(L.chart i t).symm y,?_,((L.chart i t).apply_symm_apply y).symm⟩
      by_contra! hn
      apply hm
      change L.chart i t ((x.val u).val (A.rho a) (A.rho b) ((L.chart i t).symm y)) = y
      rw [fixes (hx u) a b _ hn,Equiv.apply_symm_apply]
  exact (hm (hv.off i a b y (fun t ht hy => he ⟨t,ht,hy⟩))).elim

end HTFirst.Local
