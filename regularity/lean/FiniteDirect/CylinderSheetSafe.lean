import FiniteDirect.CylinderSheetIdeal

/-! The interpolation is admissible on an open set of parameters.
The universal quantifier over the compact coefficient interval is essential. -/

noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Family n k} {d : FramedCover n m (X k)} {b : Buffer d}

def Safe (t : Lift u d b) (D : Registry b) (x : X k) (C : Param n m) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, Good D x (core t (coord x) C s 0) (fderiv ℝ (core t (coord x) C s) 0)

theorem safe_ideal (t : Lift u d b) (D : Registry b) (c : Bool) (x : Edge k) :
    Safe t D (inc c x) (central d (inc c x)) := by
  intro s _
  rw [(core_ideal t c x s).1,(core_ideal t c x s).2]
  exact Good.center _ _

theorem safe_open (t : Lift u d b) (D : Registry b) :
    IsOpen {p : X k × Param n m | Safe t D p.1 p.2} := by
  let B := (X k × Param n m) × ℝ
  let H := fun z : B => core t (coord z.1.1) z.1.2 z.2
  let J := fun z : B => ((coord z.1.1),z.1.2,z.2)
  have hJ : Continuous J := ((coord_cont k).comp continuous_fst.fst).prodMk
    (continuous_fst.snd.prodMk continuous_snd)
  have hv : Continuous (fun z : B => H z 0) := by
    let G := fun p : MixInputs n m k => core t p.1 p.2.1 p.2.2 0
    have hG : ContDiff ℝ FiniteDirect.order G :=
      core_smooth t contDiff_fst contDiff_snd.fst contDiff_snd.snd contDiff_const
    exact hG.continuous.comp hJ
  have hd : Continuous (fun z : B => fderiv ℝ (H z) 0) := (core_slope_cont t).comp hJ
  let V := {z : B | Good D z.1.1 (H z 0) (fderiv ℝ (H z) 0)}
  have ho : IsOpen V :=
    (Good.open_good D).preimage (continuous_fst.fst.prodMk (hv.prodMk hd))
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have he : ({x} : Set (X k × Param n m)) ×ˢ Icc (0:ℝ) 1 ⊆ V := by
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact hx s hs
  obtain ⟨U,W,hu,_,hx',hw,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho he
  exact mem_of_superset (hu.mem_nhds (hx' (mem_singleton x))) (fun p hp s hs =>
    h (show (p,s) ∈ U ×ˢ W from ⟨hp,hw hs⟩))

end FiniteDirect.Recovery.Cylinder
