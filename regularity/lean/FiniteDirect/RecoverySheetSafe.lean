import FiniteDirect.RecoverySheetIdeal

/-! The interpolation is admissible on an open set of parameters.
The universal quantifier over the compact coefficient interval is essential. -/

noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Fin (k+2) → Cell n k} {d : FramedCover n m (Disk k)} {b : Buffer d}


def Safe (t : DiskTrace u d b) (D : Registry b) (x : Disk k) (C : Param n m) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, Good D x (core t x.val C s 0) (fderiv ℝ (core t x.val C s) 0)

theorem safe_ideal (t : DiskTrace u d b) (D : Registry b) (x : Edge k) :
    Safe t D x.val (central d x.val) := by
  intro s _
  rw [(core_ideal t x s).1,(core_ideal t x s).2]
  exact Good.center _ _

theorem safe_open (t : DiskTrace u d b) (D : Registry b) :
    IsOpen {p : Disk k × Param n m | Safe t D p.1 p.2} := by
  let B := (Disk k × Param n m) × ℝ
  let H := fun z : B => core t z.1.1.val z.1.2 z.2
  let J := fun z : B => (z.1.1.val,z.1.2,z.2)
  have hJ : Continuous J := continuous_fst.fst.subtype_val.prodMk
    (continuous_fst.snd.prodMk continuous_snd)
  have hv : Continuous (fun z : B => H z 0) := by
    let G := fun p : SheetInputs n m k => core t p.1 p.2.1 p.2.2 0
    have hG : ContDiff ℝ FiniteDirect.order G :=
      core_smooth t contDiff_fst contDiff_snd.fst contDiff_snd.snd contDiff_const
    exact hG.continuous.comp hJ
  have hd : Continuous (fun z : B => fderiv ℝ (H z) 0) := (core_slope_cont t).comp hJ
  let V := {z : B | Good D z.1.1 (H z 0) (fderiv ℝ (H z) 0)}
  have ho : IsOpen V :=
    (Good.open_good D).preimage (continuous_fst.fst.prodMk (hv.prodMk hd))
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have he : ({x} : Set (Disk k × Param n m)) ×ˢ Icc (0:ℝ) 1 ⊆ V := by
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact hx s hs
  obtain ⟨U,W,hu,_,hx',hw,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho he
  exact mem_of_superset (hu.mem_nhds (hx' (mem_singleton x))) (fun p hp s hs =>
    h (show (p,s) ∈ U ×ˢ W from ⟨hp,hw hs⟩))

omit [FiniteDirect.Regularity] in
theorem compact_tube_zero {X V : Type} [TopologicalSpace X] [TopologicalSpace V] [Zero V]
    {K : Set X} (hk : IsCompact K) (U : Set (X × V))
    (h : ∀ x ∈ K, U ∈ 𝓝 (x,0)) :
    ∀ᶠ e in 𝓝 (0:V), ∀ x ∈ K, (x,e) ∈ U := by
  have he : K ×ˢ ({0} : Set V) ⊆ interior U := by
    rintro ⟨x,e⟩ ⟨hx,he⟩
    obtain rfl := mem_singleton_iff.mp he
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨B,W,_,hw,hB,hW,hsub⟩ := generalized_tube_lemma hk isCompact_singleton isOpen_interior he
  filter_upwards [hw.mem_nhds (hW (mem_singleton _))] with e he
  exact fun x hx => interior_subset (hsub (show (x,e) ∈ B ×ˢ W from ⟨hB hx,he⟩))

end FiniteDirect.Recovery
