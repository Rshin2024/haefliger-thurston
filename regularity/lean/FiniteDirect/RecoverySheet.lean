import FiniteDirect.RecoverySheetApprox
import FiniteDirect.RecoveryTraceMask
import FiniteDirect.RecoveryBranch

/-! Relative realization at a prescribed positive finite differentiability order.
On a neighborhood of the boundary the last coordinate uses the actual nonlinear
boundary charts. Away from the safe interpolation locus it is just B(x) + z.
The cutoff is a function of x alone, so the vertical differential is unaffected
by derivatives of the cutoff.
-/

noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Fin (k+2) → Cell n k} {d : FramedCover n m (Disk k)} {b : Buffer d}


theorem sheet_cutoff (t : DiskTrace u d b) (D : Registry b)
    (A : Parameters (k+1) → Param n m) (hA : Continuous A)
    (hs : ∀ x : Edge k, Safe t D x.val (A x.val.val)) :
    ∃ β : Parameters (k+1) → ℝ, ContDiff ℝ ∞ β ∧
      (∀ x, β x ∈ Icc 0 1) ∧
      (∀ x : Edge k, ∀ᶠ y in 𝓝 x.val.val, β y = 1) ∧
      (∀ x : Disk k, ¬ Safe t D x (A x.val) → β x.val = 0) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  let K := range (fun x : Edge k => x.val.val)
  let B := {x : Disk k | Safe t D x (A x.val)}
  let L := (fun x : Disk k => x.val) '' Bᶜ
  have hk : IsClosed K :=
    (isCompact_range (continuous_subtype_val.comp continuous_subtype_val)).isClosed
  have hb : IsOpen B := (safe_open t D).preimage
    (continuous_id.prodMk (hA.comp continuous_subtype_val))
  have hl : IsClosed L := (hb.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have hdis : Disjoint K L := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy,he⟩
    have hyx : y = x.val := Subtype.ext he
    subst y
    exact hy (hs x)
  obtain ⟨β,hβ,hr,hkβ,hlβ⟩ := smooth_mask hk hl hdis
  exact ⟨β,hβ,hr,fun x => hkβ _ ⟨x,rfl⟩,
    fun x hx => (hlβ _ ⟨x,hx,rfl⟩).self_of_nhds⟩

/-- Recover all boundary germs on a single finite-order parameter sheet.
Only the individual boundary charts are differentiated. -/
theorem relative_sheet (t : DiskTrace u d b) (D : Registry b) : Nonempty (Sheet u D) := by
  obtain ⟨A,hA,hp,hg,hb,hs⟩ := relative_coefficients t D
  obtain ⟨β,hβ,hr,hβ1,hβ0⟩ := sheet_cutoff t D A hA.continuous hs
  let F := fun p : Parameters (k+1) × Model n => core t p.1 (A p.1) (β p.1) p.2
  have hF : ContDiff ℝ FiniteDirect.order F :=
    core_smooth t contDiff_fst (hA.comp contDiff_fst)
      ((hβ.of_le (by simp)).comp contDiff_fst) contDiff_snd
  refine ⟨⟨F,hF,?_,?_,read_of_mixture t D A hA.continuous hp hb F ?_⟩⟩
  · exact fun x _ => hp x
  · intro x
    change Good D x (core t x.val (A x.val) (β x.val) 0)
      (fderiv ℝ (core t x.val (A x.val) (β x.val)) 0)
    by_cases h : Safe t D x (A x.val)
    · exact h _ (hr _)
    rw [hβ0 x h,(core_zero t x.val (A x.val)).1,(core_zero t x.val (A x.val)).2]
    exact hg x
  · intro y z
    change core t y.val.val (A y.val.val) (β y.val.val) z = _
    rw [(hβ1 y).self_of_nhds]
    exact core_one t A _ _

end FiniteDirect.Recovery
