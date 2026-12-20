import FiniteDirect.RecoveryExtract
import FiniteDirect.FrameDirect
import FiniteDirect.PlainCompare

/-! # One homotopy group suffices for free nullhomotopies

The degree-zero group is available directly in positive codimension.
Thus a hypothesis in just the test degree yields the nullhomotopies
used to extract the disk cover. The argument also applies at an arbitrary
point of the independent presentation of the derivative fiber.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms

variable {n m k : ℕ}

theorem null_of_pi (hn : 0 < n) (y : Framed n)
    (hp : Subsingleton (HomotopyGroup.Pi k (Framed n) y)) :
    ∀ f : C(Edge k,Framed n), ∃ z, f.Homotopic (ContinuousMap.const _ z) := by
  intro f
  rcases Nat.eq_zero_or_pos k with e|hk
  · subst k
    exact Front.contract hn f
  have h₀ := Fast.initial_at n hn y (fun _ h => Front.contract h) 0 hn
  exact ⟨y, Extension.collapse_null hk h₀ hp (SphereGlue.project k)
    (project_surjective hk) (project_time_quotient hk)
    (fun e => project_fibers e)
    (fun s t a b => (project_fibers_iff s t).mpr (.inr ⟨a,b⟩)) f⟩

theorem null_of_plain_pi (hn : 0 < n) (y : PlainFiniteHaefliger.Framed n)
    (hp : Subsingleton (HomotopyGroup.Pi k (PlainFiniteHaefliger.Framed n) y)) :
    ∀ f : C(Edge k,Framed n), ∃ z, f.Homotopic (ContinuousMap.const _ z) := by
  let _ := hp
  exact null_of_pi hn (PlainFiniteHaefliger.fiberHomeo n y)
    (PlainFiniteHaefliger.homotopyEquivAt n y k).symm.injective.subsingleton

theorem plain_nontrivial_of_not_null (hn : 0 < n)
    (h : ¬ ∀ f : C(Edge k,Framed n), ∃ z, f.Homotopic (ContinuousMap.const _ z))
    (y : PlainFiniteHaefliger.Framed n) :
    Nontrivial (HomotopyGroup.Pi k (PlainFiniteHaefliger.Framed n) y) := by
  rw [← not_subsingleton_iff_nontrivial]
  exact fun hp => h (null_of_plain_pi hn y hp)

theorem disk_match_of_plain_pi (hn : 0 < n) (y : PlainFiniteHaefliger.Framed n)
    (hp : Subsingleton (HomotopyGroup.Pi k (PlainFiniteHaefliger.Framed n) y))
    (d : FramedCover n m (Edge k)) :
    ∃ l, ∃ D : FramedCover n l (Disk k), Nonempty (DiskMatch d D) :=
  disk_match d (null_of_plain_pi hn y hp)

#print axioms null_of_plain_pi
#print axioms plain_nontrivial_of_not_null
#print axioms disk_match_of_plain_pi

end FiniteDirect.Recovery
