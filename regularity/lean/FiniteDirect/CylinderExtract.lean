import FiniteDirect.CylinderExtractCuts
import FiniteDirect.CylinderFrames

/-!
# A single cylinder atlas recovering the two boundary atlases

The extraction makes a common finite choice of cuts, while the original
index types and the readings at the two ends may differ.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery.Cylinder
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms

variable {n k : ℕ}

theorem match_ends {m : Bool → ℕ} (d : ∀ c, FramedCover n (m c) (Edge k))
    (f : C(X k, Framed n)) (hf : ∀ c x, f (inc c x) = (d c).realize x) :
    ∃ l, ∃ D : FramedCover n l (X k), ∀ c, Nonempty (Match c (d c) D) := by
  obtain ⟨F,hM,hF⟩ := boundary_frames d f hf
  exact Extract.of_frames d f hf F hM hF

theorem match_of_homotopic {m : Bool → ℕ} (d : ∀ c, FramedCover n (m c) (Edge k))
    (h : (d false).realize.Homotopic (d true).realize) :
    ∃ l, ∃ D : FramedCover n l (X k), ∀ c, Nonempty (Match c (d c) D) := by
  obtain ⟨H⟩ := h
  apply match_ends d H.toContinuousMap
  intro c x
  cases c with
  | false => exact H.apply_zero x
  | true => exact H.apply_one x

#print axioms match_ends
#print axioms match_of_homotopic

end FiniteDirect.Recovery.Cylinder
