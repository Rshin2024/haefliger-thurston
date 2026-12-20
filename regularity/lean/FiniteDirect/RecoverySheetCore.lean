import FiniteDirect.RecoverySheetDefs

/-! Interpolation of the two spatial formulas at an ambient parameter.
The scalar coefficient depends only on the parameter. This keeps the
vertical derivative continuous at every positive finite order. -/

noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Fin (k+2) → Cell n k} {d : FramedCover n m (Disk k)} {b : Buffer d}


abbrev SheetInputs (n m k : ℕ) := Parameters (k+1) × Param n m × ℝ

def core (t : DiskTrace u d b) (x : Parameters (k+1)) (C : Param n m)
    (s : ℝ) (z : Model n) : Param n m :=
  (C.1, (1-s) • (C.2 + z) + s • ∑ i, C.1 i (t.φ i (x,z)))

theorem core_smooth (t : DiskTrace u d b)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z → Parameters (k+1)} {C : Z → Param n m} {s : Z → ℝ} {z : Z → Model n}
    (hx : ContDiff ℝ FiniteDirect.order x) (hC : ContDiff ℝ FiniteDirect.order C)
    (hs : ContDiff ℝ FiniteDirect.order s) (hz : ContDiff ℝ FiniteDirect.order z) :
    ContDiff ℝ FiniteDirect.order (fun a => core t (x a) (C a) (s a) (z a)) := by
  unfold core
  apply hC.fst.prodMk
  refine ((contDiff_const.sub hs).smul (hC.snd.add hz)).add (hs.smul (ContDiff.sum ?_))
  intro i _
  have hi : ContDiff ℝ FiniteDirect.order (fun a => (C a).1 i) :=
    (ContinuousLinearMap.proj i : Coef n m →L[ℝ] Op n).contDiff.comp hC.fst
  exact hi.clm_apply ((t.smooth i).comp (hx.prodMk hz))

theorem core_slope_cont (t : DiskTrace u d b) :
    Continuous (fun p : SheetInputs n m k => fderiv ℝ (core t p.1 p.2.1 p.2.2) 0) := by
  let G := fun p : SheetInputs n m k × Model n => core t p.1.1 p.1.2.1 p.1.2.2 p.2
  have hg : ContDiff ℝ FiniteDirect.order G :=
    core_smooth t contDiff_fst.fst contDiff_fst.snd.fst contDiff_fst.snd.snd contDiff_snd
  let L := ContinuousLinearMap.inr ℝ (SheetInputs n m k) (Model n)
  have he : (fun p : SheetInputs n m k => fderiv ℝ (core t p.1 p.2.1 p.2.2) 0) =
      fun p => (fderiv ℝ G (p,0)).comp L := by
    funext p
    exact (((hg.differentiable (by simp)) (p,0)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p (0 : Model n))).fderiv
  rw [he]
  exact ((hg.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_comp
    continuous_const

theorem core_zero (t : DiskTrace u d b) (x : Parameters (k+1)) (C : Param n m) :
    core t x C 0 0 = C ∧ fderiv ℝ (core t x C 0) 0 = vert n m := by
  constructor
  · simp [core]
  · have he : core t x C 0 = fun z => (C.1,C.2+z) := by
      funext z
      simp [core]
    rw [he]
    exact ((hasFDerivAt_prodMk_right (𝕜:=ℝ) C.1 (C.2+0)).comp 0
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Model n)).const_add C.2)).fderiv

theorem core_one (t : DiskTrace u d b) (A : Parameters (k+1) → Param n m)
    (x : Parameters (k+1)) (z : Model n) :
    core t x (A x) 1 z = mixture t A (x,z) := by
  simp [core,mixture]

end FiniteDirect.Recovery
