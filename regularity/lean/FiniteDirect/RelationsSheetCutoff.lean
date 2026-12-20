import FiniteDirect.RelationsSheetApprox
import FiniteDirect.RecoveryTraceMask

/-! One scalar cutoff on the ambient parameter space equals one near all
marked copies and vanishes wherever the mixture might fail the first-jet test. -/

noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι] {n m k : ℕ}
    {B : Board J ι k}
    {u : Family ι n k} {d : FramedCover n m (X B)} {b : Buffer d}

theorem sheet_cutoff (t : Lift B u d b) (D : Registry b)
    (A : Space J ι k → Param n m) (hA : Continuous A)
    (hs : ∀ (c : ι) (x : Edge k), Safe t D (inc B c x) (A (coord (inc B c x)))) :
    ∃ β : Space J ι k → ℝ, ContDiff ℝ ∞ β ∧
      (∀ x, β x ∈ Icc 0 1) ∧
      (∀ (c : ι) (x : Edge k), ∀ᶠ y in 𝓝 (coord (inc B c x)), β y = 1) ∧
      (∀ x : X B, ¬ Safe t D x (A (coord x)) → β (coord x) = 0) := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  let K := ⋃ c : ι, range (fun x : Edge k => coord (inc B c x))
  let admissible := {x : X B | Safe t D x (A (coord x))}
  let L := coord '' admissibleᶜ
  have hk : IsClosed K := isClosed_iUnion_of_finite fun c =>
    (isCompact_range ((coord_cont B).comp (inc B c).continuous)).isClosed
  have hb : IsOpen admissible := (safe_open t D).preimage
    (continuous_id.prodMk (hA.comp (coord_cont B)))
  have hl : IsClosed L := (hb.isClosed_compl.isCompact.image (coord_cont B)).isClosed
  have hdis : Disjoint K L := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨c,x,rfl⟩ := Set.mem_iUnion.mp hp
    obtain ⟨y,hy,he⟩ := hq
    have hyx : y = inc B c x := coord_inj B he
    subst y
    exact hy (hs c x)
  obtain ⟨β,hβ,hr,hkβ,hlβ⟩ := smooth_mask hk hl hdis
  exact ⟨β,hβ,hr,fun c x => hkβ _ (Set.mem_iUnion.mpr ⟨c,x,rfl⟩),
    fun x hx => (hlβ _ ⟨x,hx,rfl⟩).self_of_nhds⟩

/-- A single permitted finite-order map on the ambient board, agreeing with
the actual nonlinear mixture on each marked copy for every transverse variable. -/
theorem relative_map (t : Lift B u d b) (D : Registry b) :
    ∃ (A : Space J ι k → Param n m), ContDiff ℝ FiniteDirect.order A ∧
      (∀ x : X B, b.Permitted x (A (coord x))) ∧ Branch D A ∧
      ∃ F : Space J ι k × Model n → Param n m, ContDiff ℝ FiniteDirect.order F ∧
        (∀ x : X B, ∀ z, b.Permitted x (F (coord x,z))) ∧
        (∀ x : X B, Good D x (F (coord x,0)) (fderiv ℝ (fun z => F (coord x,z)) 0)) ∧
        (∀ (c : ι) (y : Edge k) (z : Model n),
          F (coord (inc B c y),z) = mixture t A (coord (inc B c y),z)) := by
  obtain ⟨A,hA,hp,hg,hb,hs⟩ := relative_coefficients t D
  obtain ⟨β,hβ,hr,hβ1,hβ0⟩ := sheet_cutoff t D A hA.continuous hs
  let F := fun p : Space J ι k × Model n => core t p.1 (A p.1) (β p.1) p.2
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
    change core t (coord (inc B c y)) (A (coord (inc B c y))) (β (coord (inc B c y))) z = _
    rw [(hβ1 c y).self_of_nhds]
    exact core_one t A _ _

end FiniteDirect.Recovery.Relations
