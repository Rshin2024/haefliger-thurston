import FiniteDirect.RecoveryBoundary
import FiniteDirect.RecoveryLocal
import FiniteDirect.RecoveryTrace
import FiniteDirect.RecoveryExtractNull
import FiniteDirect.RecoveryRead
import FiniteDirect.RecoveryCone
import FiniteDirect.RecoveryScale

/-! # Direct recovery of the box complex from the framed germ space -/
noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff
variable [FiniteDirect.Regularity] {n k N : ℕ}

def Relative (n k : ℕ) : Prop :=
  ∀ {m : ℕ} {u : Fin (k+2) → Cell n k}
    {d : FramedCover n m (Disk k)} {b : Buffer d},
      DiskTrace u d b → ∀ D : Registry b, Nonempty (Recovery.Sheet u D)

theorem boundary_fill (rel : Relative n k)
    (null : ∀ f : C(Edge k,Framed n), ∃ y, f.Homotopic (ContinuousMap.const _ y)) :
    Fill n k := by
  intro u hu
  obtain ⟨m,d,⟨charts⟩⟩ := boundary_atlas (local_read hu)
  obtain ⟨l,d',⟨matchD⟩⟩ := disk_match d null
  obtain ⟨b⟩ := Buffer.exists_buffer d'
  obtain ⟨D⟩ := Registry.exists_registry b
  obtain ⟨trace⟩ := disk_trace charts matchD b
  obtain ⟨S⟩ := rel trace D
  exact read_sheet S

theorem acyclic_of_relative (n N : ℕ) (hn : 0 < n)
    (rel : ∀ k, k ≤ N → Relative n k)
    (y : PlainFiniteHaefliger.Framed n)
    (h : ∀ i ≤ N, Subsingleton (π_ i (PlainFiniteHaefliger.Framed n) y)) :
    Strip.Acyclic (Box.obj (unitRegion n)) N :=
  acyclic_unit (acyclic_at_center
    (fun k hk => boundary_fill (rel k hk) (null_of_plain_pi hn y (h k hk))))

end FiniteDirect.Recovery
