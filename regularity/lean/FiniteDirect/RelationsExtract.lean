import FiniteDirect.RelationsExtractCuts
import FiniteDirect.RelationsFrames

/-!
# A common framed cover of a board with prescribed boundary readings

The correction of the frames uses the extension property once. All
marked spheres then use the same finite cover and its same cut labels.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms

variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

theorem match_ends (B : Board J ι k) (hB : Extends B) {m : ι → ℕ}
    (d : ∀ c, FramedCover n (m c) (Edge k))
    (f : C(X B, Framed n)) (hf : ∀ c x, f (inc B c x) = (d c).realize x) :
    ∃ l, ∃ D : FramedCover n l (X B), ∀ c, Nonempty (Match B c (d c) D) := by
  obtain ⟨F,hM,hF⟩ := boundary_frames B hB d f hf
  exact Extract.of_frames B d f hf F hM hF

#print axioms match_ends

end FiniteDirect.Recovery.Relations
