import FiniteDirect.RecoveryFramesExtend

/-!
# Relative lifting of the normal bundle frames

For disk data with a prescribed cone on the boundary, the lifted frame
at time zero is corrected by a single continuous right multiplication.
All active original slots then have their given frames exactly.
-/
noncomputable section
variable [FiniteDirect.Regularity]

namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteGerms.ReadCut FiniteGerms.LiftFrame Filter Set
open scoped Topology unitInterval

variable {n m k : ℕ}

namespace BoundaryFrame

omit [FiniteDirect.Regularity] in
def adjust {z : BGL n} (F : Frame z) (g : FiniteGerms.GL (Model n)) : Frame z where
  M t := F.M t * g
  agrees h h' := by rw [← mul_assoc,F.agrees h h']

end BoundaryFrame

/-- This retains the prescribed boundary frame on each of its live cuts. -/
theorem boundary_frames (d : FramedCover n m (Edge k)) (f : C(Disk k, Framed n))
    (hf : ∀ x : Edge k, f x.val = d.realize x) :
    ∃ F : ∀ x : Disk k, Frame (normalBundle n (f x).val.1),
      (∀ t, ContinuousOn (fun x => (F x).M t)
        {x | Live (bar (FiniteGerms.GL (Model n))) t (normalBundle n (f x).val.1)}) ∧
      ∀ (x : Edge k) (t : ℝ) (a : IX m), At (d.w x) t a → (F x.val).M t = d.M a x := by
  let H := fun p : Disk k × I => (f p.1).val.2 p.2
  have hc : Continuous H :=
    (f.continuous.subtype_val.snd.comp continuous_fst).eval continuous_snd
  have hstart (x : Disk k) : H (x,0) = normalBundle n (f x).val.1 :=
    (f x).property.1
  have hend (x : Disk k) : H (x,1) = vertex n := (f x).property.2
  obtain ⟨F,hF,h₁⟩ := lift_paths hc hend
  let e := fun z : Edge k × I => (z.1.val,z.2)
  have he (z : Edge k × I) : H (e z) = BoundaryFrame.path d z := by
    change (f z.1.val).val.2 z.2 = (d.realize z.1).val.2 z.2
    rw [hf]
  let B := fun z => (F (e z)).rebase (he z)
  have hB (t : ℝ) : ContinuousOn (fun z => (B z).M t)
      {z | active t (BoundaryFrame.path d z)} := by
    have ce : Continuous e := continuous_fst.subtype_val.prodMk continuous_snd
    refine (hF t).comp ce.continuousOn ?_
    intro z hz
    change active t (H (e z))
    rw [he]
    exact hz
  have hu (x : Edge k) (t : ℝ) (h : active t (BoundaryFrame.path d (x,1))) :
      (B (x,1)).M t = 1 :=
    h₁ (e (x,1)) rfl t (by rw [he]; exact h)
  obtain ⟨G,hG⟩ := BoundaryFrame.extend d B hB hu
  let Z := fun x => (F (x,0)).rebase (hstart x)
  have hZ (t : ℝ) : ContinuousOn (fun x => (Z x).M t)
      {x | active t (normalBundle n (f x).val.1)} := by
    refine (hF t).comp (continuous_id.prodMk (continuous_const (y := (0:I)))).continuousOn ?_
    intro x hx
    change active t (H (x,0))
    rw [hstart]
    exact hx
  exact ⟨fun x => BoundaryFrame.adjust (Z x) (G x),
    fun t => (hZ t).mul G.continuous.continuousOn, hG⟩

end FiniteDirect.Recovery
