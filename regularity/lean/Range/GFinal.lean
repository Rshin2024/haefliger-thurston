import Range.GNest
import Range.GExtend

/-! # Coherent small-cell carriers for the mixed-chain comparison

The radius is uniform over all flags and parameter cells. On a proper
face the child's entire used region fits inside its parent's region.
The proof includes equality-length selections and empty collections.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport HTRange.R

theorem local_exists {p n r B : ℕ} (D : ArrowData p n r B)
    {W : Shape p B → Set (Set (E n))}
    (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ()))
    (hr : 1 ≤ r) (hp : p < n) :
    ∃ ρ : ℝ, 0 < ρ ∧ Nonempty (Local D A ρ) := by
  obtain ⟨C⟩ := coherent D hr hp
  obtain ⟨d⟩ := C.bands A hr
  obtain ⟨ρ,hρ,move⟩ := d.mesh
  let H (k : ℕ) (c : SmallCell p B ρ k) : Region d c :=
    Classical.choice (Region.choose d c (move k c))
  refine ⟨ρ,hρ,⟨{
    V := fun c => (H _ c).total
    P := fun c => (H _ c).partition
    openV := fun c => (H _ c).open_total
    balls := fun c => (H _ c).balls
    F := C.read
    into := fun c => (H _ c).into
    nested := fun c e i => Region.nested H c e i
    face := C.read_face
    constant := C.read_constant
    vertex := C.read_vertex
  }⟩⟩

#print axioms local_exists

end HTRange.Geo
