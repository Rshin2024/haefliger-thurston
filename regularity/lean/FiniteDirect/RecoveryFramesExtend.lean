import FiniteDirect.RecoveryFramesCone

/-! The right discrepancy of the two boundary lifts extends over the disk. -/
noncomputable section
variable [FiniteDirect.Regularity]

namespace FiniteDirect.Recovery.BoundaryFrame

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteGerms.ReadCut FiniteGerms.LiftFrame Filter Set
open scoped Topology unitInterval

variable {n m k : ℕ} (d : FramedCover n m (Edge k))

lemma initial {x : Edge k} {t : ℝ} {a : IX m} (ha : At (d.w x) t a) :
    At (weight d (x,0)) t a.castSucc := by
  change At (weights (d.w x) 0) t a.castSucc
  rw [weights_zero]
  have e := (at_insert (Fin.last (m+1))).mpr ha
  rw [Fin.succAbove_last] at e
  exact e

lemma terminal (x : Edge k) : ∃ t, At (weight d (x,1)) t (Fin.last (m+1)) := by
  apply at_exists
  rw [weight,weights_last]
  exact zero_lt_one

theorem extend (F : ∀ z : Edge k × I, Frame (path d z))
    (hF : ∀ t, ContinuousOn (fun z => (F z).M t) {z | active t (path d z)})
    (hone : ∀ (x : Edge k) (t : ℝ), active t (path d (x,1)) → (F (x,1)).M t = 1) :
    ∃ G : C(Disk k,FiniteGerms.GL (Model n)),
      ∀ (x : Edge k) (t : ℝ) (a : IX m), At (d.w x) t a →
        (F (x,0)).M t * G x.val = d.M a x := by
  obtain ⟨g, hg⟩ := ratio d F hF
  have endval (x : Edge k) : g (x,1) = 1 := by
    obtain ⟨t,ht⟩ := terminal d x
    have h := hg _ _ _ ht
    rw [hone x t (live d ht),one_mul,seq,append_last] at h
    exact h
  let u : C(Edge k,FiniteGerms.GL (Model n)) :=
    ⟨fun x => g (x,0),g.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let H : C(I × Edge k,FiniteGerms.GL (Model n)) :=
    ⟨fun q => g (q.2,unitInterval.symm q.1),
      g.continuous.comp (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))⟩
  have h₀ (x : Edge k) : H (0,x) = 1 := by
    change g (x,unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,endval]
  have h₁ (x : Edge k) : H (1,x) = u x := by
    change g (x,unitInterval.symm 1) = g (x,0)
    rw [unitInterval.symm_one]
  obtain ⟨G,hG⟩ := Closed.Extension.exists_extension u H h₀ h₁
  refine ⟨G,?_⟩
  intro x t a ha
  have hi := initial d ha
  rw [hG]
  exact (hg _ _ _ hi).trans (original d _ _ (at_pos hi).ne')

end FiniteDirect.Recovery.BoundaryFrame
