import FiniteDirect.Order
import FiniteDirect.BoxCycle
import FiniteDirect.Above
import FiniteDirect.FrameThick
import FiniteDirect.FrameTrackFaces
import FiniteDirect.FrameDirect

/-!
# The finite-order framed fiber through degree n+1

The upper interval uses integral acyclicity of spatial cube germs
and the spherical transfer. The initial interval uses the direct
geometric contraction. No geometric comparison is assumed.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools
open scoped Topology
open FiniteGerms CategoryTheory.Limits

def JointVanishing (n : ℕ) : Prop :=
  IsZero ((FiniteTransport.simplicial n).homology (ModuleCat.of ℤ ℤ) 1)

theorem step_direct {n i : ℕ} (hv : JointVanishing n) (hi : 2 ≤ i) (hu : i ≤ n+1)
    (low : ∀ j < i, Subsingleton (π_ j (Framed n) (basepoint n))) :
    Subsingleton (π_ i (Framed n) (basepoint n)) :=
  Above.kill hi (FiniteTransport.Box.cube n hv) hu low Front.thick_family
    (fun t => t.transport)

theorem direct_from_one (n : ℕ) (hn : 0 < n) (hv : JointVanishing n)
    (h₁ : Subsingleton (π_ 1 (Framed n) (basepoint n)))
    (i : ℕ) (hi : i ≤ n+1) :
    Subsingleton (π_ i (Framed n) (basepoint n)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _|(_|j)
    · exact Front.through_lower 0 n hn
    · exact h₁
    exact step_direct hv (by omega) hi fun k hk => ih k hk (by omega)

theorem direct_above_one (n : ℕ) (hn : 2 ≤ n) (hv : JointVanishing n) :
    ∀ i : ℕ, i ≤ n+1 → Subsingleton (π_ i (Framed n) (basepoint n)) :=
  direct_from_one n (by omega) hv (Front.through_lower 1 n hn)

end FiniteOrderTools
