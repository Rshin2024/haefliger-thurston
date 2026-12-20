import Pair.BRawDefs
import Orbit.VIndex

/-! Descend the selected scalar rows to the orbit of least representatives. -/
noncomputable section
namespace HTPair.B

variable {G : Type} [Group G] [Countable G]
  {s : HTOrbit.V.Space G} {x : s.X}
  {F : Fin 2 → G} {flatG : G → Prop} {W : G × Fin 2 → G → ℝ}

/-- The finite-set bound on pairwise untied labels gives square summability
on the chosen set of representatives. -/
theorem RawTest.sq (h : RawTest s x F flatG W) (j : G × Fin 2) :
    Summable (fun u : s.O x => (W j u.val)^2) := by
  obtain ⟨c,hc⟩ := h.bound j
  refine summable_of_sum_le (c := c) (fun _ => sq_nonneg _) ?_
  intro D
  let ι : s.O x ↪ G := Function.Embedding.subtype (s.first x)
  have hv : s.ValidFin x (D.map ι) := by
    intro a ha b hb ht
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hb
    change s.tie x u.val v.val at ht
    rw [← s.rep_eq, s.rep_val, s.rep_val] at ht
    exact congrArg ι ht
  have hb := hc _ hv
  rw [Finset.sum_map] at hb
  exact hb

/-- The permutation action is left multiplication followed by taking the
least representative. Tied rows make this normalization invisible. -/
theorem RawTest.nonempty (h : RawTest s x F flatG W) : Nonempty (Test F flatG) := by
  refine ⟨{
    Q := s.O x
    act := s.ρ x
    W := fun g i u => W (g,i) u.val
    law := ?_
    sq := fun g i => h.sq (g,i)
    zero := fun g hg i u => h.zero g hg i u.val
    miss := fun i j hij u => h.miss i j hij u.val
    equal := fun u => h.equal u.val
    pos := ⟨s.o x, ?_⟩
  }⟩
  · intro g k i u
    exact (h.law g k i u.val).trans
      (congrArg (W (k,i) u.val + ·) (h.tied (g,i) _ _ (s.ρ_tie x k u)).symm)
  · rw [s.o_val]
    exact h.pos

end HTPair.B
