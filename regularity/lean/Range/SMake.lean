import Range.SRead
import Range.SBundle

/-! Choose simultaneous marked representatives for every cell and every
simplex in the support of the input chain. -/
noncomputable section
namespace HTRange.S

variable {n r p k B : ℕ} {M : Marks} {C : ℝ}

/-- Transport the placement of a shape to its specified cell dimension. -/
theorem place_cell (sim : Simultaneous n r p B) (g : Grid p n (r-1) B)
    (hg : g.Good) (hB : 2 ≤ B) (s : Cell p B k)
    (q : YObj n r M Set.univ p) (hq : Good C q) :
    ∃ u : YObj n r M (g.K s.val.slots) k,
      g.Places s.val.slots (fun a => readAt B s.V q a.val) u := by
  rcases s with ⟨s, rfl⟩
  exact place_shape sim g hg hB s q hq

theorem bundle_exists (sim : Simultaneous n r p B) (g : Grid p n (r-1) B)
    (hg : g.Good) (hB : 2 ≤ B) (z : Seeds n r p M)
    (hz : ∀ x ∈ z.support, Good C x) : Nonempty (Bundle g z) := by
  have pick {j : ℕ} (s : Cell p B j) (x : z.support) :
      ∃ u : YObj n r M (g.K s.val.slots) j,
        g.Places s.val.slots (fun a => readAt B s.V x.val a.val) u :=
    place_cell sim g hg hB s x.val (hz x.val x.property)
  exact ⟨{
    u := fun s x => Classical.choose (pick s x)
    places := fun s x => Classical.choose_spec (pick s x) }⟩

end HTRange.S
