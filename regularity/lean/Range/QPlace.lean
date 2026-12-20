import Range.QRow

/-! # Simultaneous placement of all marked entries in the ambient compactum -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {n r p B : ℕ}

theorem simultaneous (hr : 1 ≤ r) (hB : 2 ≤ B) : Simultaneous n r p B := by
  intro g D hD hc sep k M f C size
  obtain ⟨b,hb⟩ := g.place_row hr hB hD hc sep
    (fun a => (f a).base) (fun a => (size a).base)
  choose u hu using fun (i : M.B) (l : Fin (M.len i)) =>
    g.place_row hr hB hD hc sep (fun a => (f a).entry i l)
      (fun a => (size a).entry i l)
  have hsep : Pairwise fun i j => Disjoint (moved b (u i)) (moved b (u j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hix hjx
    obtain ⟨l,s,hi⟩ := hix
    obtain ⟨m,t,hj⟩ := hjx
    by_cases h : ∃ a : D, x ∈ g.slot a.val
    · obtain ⟨a,ha⟩ := h
      obtain ⟨y,hy⟩ := (g.sim a.val).surjective x
      rw [Grid.sim_apply] at hy
      subst x
      have h1 := (g.chart_mem a.val y).mp ha
      rw [(hu i l).chart a s y h1,hb.chart a s y h1] at hi
      rw [(hu j m).chart a t y h1,hb.chart a t y h1] at hj
      have hi' : y ∈ moved (f a).base ((f a).entry i) :=
        ⟨l,s,fun e => hi (congrArg (g.chart a.val) e)⟩
      exact Set.disjoint_left.mp ((f a).disjoint hij) hi'
        ⟨m,t,fun e => hj (congrArg (g.chart a.val) e)⟩
    · have hn : ∀ a : D, x ∉ g.slot a.val := fun a hx => h ⟨a,hx⟩
      exact hi (((hu i l).off s x hn).trans (hb.off s x hn).symm)
  exact ⟨⟨b,u,hsep⟩,hb,hu⟩

#print axioms simultaneous
end HTRange
