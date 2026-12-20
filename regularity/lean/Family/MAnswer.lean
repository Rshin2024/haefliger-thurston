import Family.MPlain
import Family.MVerified

/-! The chain-level formulation follows from the same family of tori. -/
noncomputable section
namespace FamilyTorus
open HTFamily

variable {d : ℕ}

private theorem outside (x : E d) (R : ℝ) :
    x ∉ Metric.closedBall (0 : E d) R ↔ R < ‖x‖ := by
  simp [Metric.mem_closedBall,dist_zero_right]

private theorem control {f : Map (d+1)} (h : Diffeo f) : ∃ C : ℝ, ctrl C (d:=d) f := by
  obtain ⟨hf,hb,R,hs⟩ := h
  exact G.has_ctrl f ⟨R,fun x hx => hs x ((outside x R).mp hx)⟩ hf hb

private theorem small {δ ε : ℝ} {f : Map (d+1)} (h : Critical.Small (d+1) 1 ε f)
    (he : ε < δ) : Small δ f := by
  have hs (x : E d) (hx : 1 < ‖x‖) : f x = x :=
    h.supp x ((outside x 1).mpr hx)
  exact ⟨⟨h.regular,h.back,1,hs⟩,hs,fun j hj x => (h.size x j hj).trans_lt he⟩

private theorem increase {C N : ℝ} {f : D d} (h : ctrl C f) (hC : C ≤ N) :
    ctrl N f := ⟨h.1.mono hC hC,h.2.mono hC hC⟩

theorem answer : Statement := by
  intro r hr δ hδ
  obtain _|d := r
  · omega
  let : NeZero d := ⟨by omega⟩
  obtain ⟨v,w,hv,hw,hs,hb,hsize⟩ := M.budget (d:=d) (δ/2) (half_pos hδ)
  have he : w 0 < δ := (HTNegative.M.all_le hs hw 0).trans_lt
    ((hb.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  obtain ⟨F,G,hsmall,hind⟩ := M.independent_family (d:=d) (v 0) (hv 0)
  refine ⟨F,G,?_,?_⟩
  · intro b
    obtain ⟨hf,hg,hd⟩ := hsmall b
    obtain ⟨hf,hfi⟩ := hsize 0 _ hf
    obtain ⟨hg,hgi⟩ := hsize 0 _ hg
    exact ⟨small hf he,small hfi he,small hg he,small hgi he,hd,HTFamily.G.commuting hd⟩
  intro l t ht z hz k p a b c hc eq
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have point (j : Fin k) : ∃ N : ℕ,
      ctrl N (d:=d) (a j) ∧ ctrl N (d:=d) (b j) ∧ ctrl N (d:=d) (c j) := by
    obtain ⟨A,hA⟩ := control (hc j).1
    obtain ⟨B,hB⟩ := control (hc j).2.1
    obtain ⟨C,hC⟩ := control (hc j).2.2
    obtain ⟨N,hN⟩ := exists_nat_ge (max A (max B C))
    obtain ⟨ha,hbc⟩ := max_le_iff.mp hN
    obtain ⟨hb,hc⟩ := max_le_iff.mp hbc
    exact ⟨N,increase hA ha,increase hB hb,increase hC hc⟩
  choose N hN using point
  apply hind l t ht z i hi k p (Finset.univ.sup N)
  refine ⟨a,b,c,?_,eq⟩
  intro j
  have e : (N j : ℝ) ≤ ((Finset.univ.sup N : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ j))
  exact ⟨increase (hN j).1 e,increase (hN j).2.1 e,increase (hN j).2.2 e⟩

#print axioms answer

end FamilyTorus
