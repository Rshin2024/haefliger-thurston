import FiniteDirect.RecoveryExtractCuts
import FiniteDirect.RecoveryFrames

/-! # A disk atlas with the prescribed boundary readings

The map on the disk has the original boundary values. Recover the original
frames on live cuts before choosing the new disk weights. At each active
boundary label the selected original slot is locally constant.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms

variable {n m k : ℕ}

theorem disk_match_of_extension (d : FramedCover n m (Edge k))
    (f : C(Disk k, Framed n)) (hf : ∀ x : Edge k, f x.val = d.realize x) :
    ∃ l, ∃ D : FramedCover n l (Disk k), Nonempty (DiskMatch d D) := by
  obtain ⟨F,hM,hF⟩ := boundary_frames d f hf
  exact Extract.of_frames d f hf F hM hF

theorem disk_match (d : FramedCover n m (Edge k))
    (null : ∀ f : C(Edge k,Framed n), ∃ y, f.Homotopic (ContinuousMap.const _ y)) :
    ∃ l, ∃ D : FramedCover n l (Disk k), Nonempty (DiskMatch d D) := by
  obtain ⟨f,hf⟩ := extend_realization d null
  exact disk_match_of_extension d f hf

#print axioms disk_match_of_extension
#print axioms disk_match

end FiniteDirect.Recovery
