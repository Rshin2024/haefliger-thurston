import BoxCycle
import Above
import FrameThick
import FrameTrackFaces
import FrameDirect

/-!
# The smooth framed fiber in codimension at least two

The upper interval uses integral acyclicity of spatial cube germs
and the spherical transfer. The initial interval uses the direct
geometric contraction. No geometric comparison is assumed.
-/
noncomputable section
namespace HaefligerThurston
open scoped Topology
open Geometric

theorem step_direct {n i : ℕ} (hi : 2 ≤ i) (hu : i ≤ 2*n)
    (low : ∀ j < i, Subsingleton (π_ j (Framed n) (basepoint n))) :
    Subsingleton (π_ i (Framed n) (basepoint n)) :=
  Above.kill hi (SmoothTransport.Box.cube n) hu low Front.thick_family
    (fun t => t.transport)

theorem direct_from_one (n : ℕ) (hn : 0 < n)
    (h₁ : Subsingleton (π_ 1 (Framed n) (basepoint n)))
    (i : ℕ) (hi : i ≤ 2*n) :
    Subsingleton (π_ i (Framed n) (basepoint n)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _|(_|j)
    · exact Front.through_lower 0 n hn
    · exact h₁
    exact step_direct (by omega) hi fun k hk => ih k hk (by omega)

theorem direct_above_one (n : ℕ) (hn : 2 ≤ n) :
    ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Framed n) (basepoint n)) :=
  direct_from_one n (by omega) (Front.through_lower 1 n hn)

theorem direct_four :
    Subsingleton (π_ 4 (Framed 2) (basepoint 2)) :=
  direct_above_one 2 le_rfl 4 le_rfl

#print axioms step_direct
#print axioms direct_above_one
#print axioms direct_four
end HaefligerThurston
