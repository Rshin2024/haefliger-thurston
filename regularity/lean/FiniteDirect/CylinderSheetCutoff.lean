import FiniteDirect.CylinderSheetApprox
import FiniteDirect.RecoveryTraceMask

/-! One scalar cutoff on the ambient parameter space equals one near both
end faces and vanishes wherever the mixture might fail the first-jet test. -/

noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Family n k} {d : FramedCover n m (X k)} {b : Buffer d}

theorem sheet_cutoff (t : Lift u d b) (D : Registry b)
    (A : Space k → Param n m) (hA : Continuous A)
    (hs : ∀ (c : Bool) (x : Edge k), Safe t D (inc c x) (A (coord (inc c x)))) :
    ∃ β : Space k → ℝ, ContDiff ℝ ∞ β ∧
      (∀ x, β x ∈ Icc 0 1) ∧
      (∀ (c : Bool) (x : Edge k), ∀ᶠ y in 𝓝 (coord (inc c x)), β y = 1) ∧
      (∀ x : X k, ¬ Safe t D x (A (coord x)) → β (coord x) = 0) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  let K := ⋃ c : Bool, range (fun x : Edge k => coord (inc c x))
  let B := {x : X k | Safe t D x (A (coord x))}
  let L := coord '' Bᶜ
  have hk : IsClosed K := isClosed_iUnion_of_finite fun c =>
    (isCompact_range ((coord_cont k).comp (inc c).continuous)).isClosed
  have hb : IsOpen B := (safe_open t D).preimage
    (continuous_id.prodMk (hA.comp (coord_cont k)))
  have hl : IsClosed L := (hb.isClosed_compl.isCompact.image (coord_cont k)).isClosed
  have hdis : Disjoint K L := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨c,x,rfl⟩ := Set.mem_iUnion.mp hp
    obtain ⟨y,hy,he⟩ := hq
    have hyx : y = inc c x := coord_inj k he
    subst y
    exact hy (hs c x)
  obtain ⟨β,hβ,hr,hkβ,hlβ⟩ := smooth_mask hk hl hdis
  exact ⟨β,hβ,hr,fun c x => hkβ _ (Set.mem_iUnion.mpr ⟨c,x,rfl⟩),
    fun x hx => (hlβ _ ⟨x,hx,rfl⟩).self_of_nhds⟩

/-- A single permitted finite-order map on the ambient cylinder, agreeing with
the actual nonlinear mixture on each end for every transverse variable. -/
theorem relative_map (t : Lift u d b) (D : Registry b) :
    ∃ (A : Space k → Param n m), ContDiff ℝ FiniteDirect.order A ∧
      (∀ x : X k, b.Permitted x (A (coord x))) ∧ Branch D A ∧
      ∃ F : Space k × Model n → Param n m, ContDiff ℝ FiniteDirect.order F ∧
        (∀ x : X k, ∀ z, b.Permitted x (F (coord x,z))) ∧
        (∀ x : X k, Good D x (F (coord x,0)) (fderiv ℝ (fun z => F (coord x,z)) 0)) ∧
        (∀ (c : Bool) (y : Edge k) (z : Model n),
          F (coord (inc c y),z) = mixture t A (coord (inc c y),z)) := by
  obtain ⟨A,hA,hp,hg,hb,hs⟩ := relative_coefficients t D
  obtain ⟨β,hβ,hr,hβ1,hβ0⟩ := sheet_cutoff t D A hA.continuous hs
  let F := fun p : Space k × Model n => core t p.1 (A p.1) (β p.1) p.2
  have hF : ContDiff ℝ FiniteDirect.order F :=
    core_smooth t contDiff_fst (hA.comp contDiff_fst)
      ((hβ.of_le (by simp)).comp contDiff_fst) contDiff_snd
  refine ⟨A,hA,hp,hb,F,hF,fun x _ => hp x,?_,?_⟩
  · intro x
    change Good D x (core t (coord x) (A (coord x)) (β (coord x)) 0)
      (fderiv ℝ (core t (coord x) (A (coord x)) (β (coord x))) 0)
    by_cases h : Safe t D x (A (coord x))
    · exact h _ (hr _)
    rw [hβ0 x h,(core_zero t (coord x) (A (coord x))).1,
      (core_zero t (coord x) (A (coord x))).2]
    exact hg x
  · intro c y z
    change core t (coord (inc c y)) (A (coord (inc c y))) (β (coord (inc c y))) z = _
    rw [(hβ1 c y).self_of_nhds]
    exact core_one t A _ _

end FiniteDirect.Recovery.Cylinder
