import FiniteDirect.Order
import FiniteDirect.LiftFrameSweep

/-!
# Lifting compact parameter families of paths in the fat bar construction

A Lebesgue number gives a product-ball cover for all short time steps.
Sweeping each step yields a family at the final time. Apply that result
to a contraction of the entire path parameter towards its terminal end.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology unitInterval
open Set Metric ReadCut

variable {X : Type} [MetricSpace X] [CompactSpace X] {n : ℕ}
  {H : X × I → BGL n} {A : Set X}

omit [FiniteDirect.Regularity] in
lemma advance (hc : Continuous H) (fixed : ∀ x ∈ A, ∀ s t : I, H (x,s) = H (x,t))
    (h : Ready A (fun x => H (x,0))) : Ready A (fun x => H (x,1)) := by
  let U := fun r : ℝ => {p : X × I | active r (H p)}
  have cover : univ ⊆ ⋃ r, U r := by
    intro p _
    exact mem_iUnion.mpr (exists_live _ (H p))
  obtain ⟨δ,hd,k⟩ := lebesgue_number_lemma_of_metric isCompact_univ (active_open hc) cover
  have c : univ ⊆ ⋃ u : I, ball u δ := by
    intro t _
    exact mem_iUnion.mpr ⟨t,mem_ball_self hd⟩
  obtain ⟨t,h₀,mono,⟨N,hN⟩,u⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun _ => isOpen_ball) c
  have all (j : ℕ) : Ready A (fun x => H (x,t j)) := by
    induction j with
    | zero => rwa [h₀]
    | succ j ih =>
      obtain ⟨v,hv⟩ := u j
      apply sweep hc fixed (mono (Nat.le_succ j)) hd _ ih
      intro x
      obtain ⟨r,hr⟩ := k (x,v) (mem_univ _)
      refine ⟨r,fun y hy a ha => hr (show (y,a) ∈ ball (x,v) δ from ?_)⟩
      rw [mem_ball,Prod.dist_eq]
      exact max_lt hy (mem_ball.mp (hv ha))
  simpa only [hN N le_rfl] using all N

omit [FiniteDirect.Regularity] in
/-- Start at the unit frame over the constant terminal endpoint. The
transport obtained on all of X × I is still the unit frame there. -/
theorem lift_paths (h : Continuous H) (e : ∀ x, H (x,1) = vertex n) :
    Ready {p : X × I | p.2 = 1} H := by
  let P := fun z : (X × I) × I => H (z.1.1,Icc.convexComb 1 z.1.2 z.2)
  have hp : Continuous P := h.comp ((continuous_fst.comp continuous_fst).prodMk
    (Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  have start (x : X × I) : P (x,0) = vertex n := by
    unfold P
    rw [Icc.convexComb_zero,e]
  have fixed (x : X × I) (hx : x.2 = 1) (a b : I) : P (x,a) = P (x,b) := by
    unfold P
    rw [hx,Icc.convexComb_eq,Icc.convexComb_eq]
  have k := advance (A:={p : X × I | p.2 = 1}) hp fixed (Ready.start _ start)
  simpa only [P,Icc.convexComb_one] using k

end FiniteOrderTools.FiniteGerms.LiftFrame
