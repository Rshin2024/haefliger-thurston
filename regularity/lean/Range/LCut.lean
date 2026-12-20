import FiniteDirect.TransportStatement
import FiniteDirect.RecoveryTraceMask
import FiniteCritical.ComponentJets

/-!
# Spatial cutoffs for continuous families of finite-order charts

The transition to a globally defined spatial map does not require any
regularity in the parameter beyond continuity of the spatial jets.
-/

noncomputable section
namespace HTRange.Local
open FiniteTransport Critical.Component Set Filter
open scoped ContDiff Topology

variable {n r : ℕ} {U K : Set (E n)}

/-- Equal to one on an open neighborhood of K, with compact support in U. -/
theorem cutoff (hK : IsCompact K) (hU : IsOpen U) (hk : K ⊆ U) :
    ∃ (D : Set (E n)) (χ : E n → ℝ), IsCompact D ∧ D ⊆ U ∧ ContDiff ℝ ∞ χ ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ ∀ x ∉ D, χ x = 0 := by
  obtain ⟨D,hd,hin,hs⟩ := exists_compact_between hK hU hk
  have sep : Disjoint K (interior D)ᶜ :=
    Set.disjoint_left.mpr (fun _ h e => e (hin h))
  obtain ⟨χ,hχ,_,onK,off⟩ := FiniteDirect.Recovery.smooth_mask
    hK.isClosed isOpen_interior.isClosed_compl sep
  exact ⟨D,χ,hd,hs,hχ,onK,fun x hx => (off x (fun e => hx (interior_subset e))).self_of_nhds⟩

/-- The spatial cutoff is composed with the family using the smooth
scalar action on ℝ × E n and the product of two continuous-jet maps. -/
theorem mul_jets {T : Type} [TopologicalSpace T] {f : T → E n → E n}
    (hf : Critical.Component.Jets r f) {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Critical.Component.Jets r (fun t x => χ x • f t x) := by
  let L := ContinuousLinearMap.inl ℝ ℝ (E n)
  let R := ContinuousLinearMap.inr ℝ ℝ (E n)
  have hl : Jets r (fun _ : T => L ∘ χ) :=
    Jets.const ((L.contDiff.comp hχ).of_le (by simp))
  have hr : Jets r (fun t => R ∘ f t) :=
    hf.apply_local (u := R) (fun _ _ => R.contDiff.contDiffAt)
  have pair : Jets r (fun t x => (χ x, f t x)) := by
    simpa only [Function.comp_def,Pi.add_def,L,R,ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using hl.add hr
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E n => p.1 • p.2) :=
    contDiff_fst.smul contDiff_snd
  exact pair.apply_local (u := fun p => p.1 • p.2) (fun _ _ => hs.contDiffAt)

/-- Globalize a chart defined on U by smoothly vanishing outside a
compact subset of U. Its supplied total values off U are immaterial. -/
theorem smooth_cut {φ : E n → E n} (hφ : ContDiffOn ℝ r φ U) (ho : IsOpen U)
    {D : Set (E n)} (hd : IsCompact D) (hs : D ⊆ U) {χ : E n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (off : ∀ x ∉ D, χ x = 0) :
    ContDiff ℝ r (fun x => χ x • φ x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ D
  · exact (hχ.contDiffAt.of_le (by simp)).smul (hφ.contDiffAt (ho.mem_nhds (hs hx)))
  apply (contDiffAt_const (c := (0 : E n))).congr_of_eventuallyEq
  filter_upwards [hd.isClosed.isOpen_compl.mem_nhds hx] with y hy
  rw [off y hy,zero_smul]

end HTRange.Local
