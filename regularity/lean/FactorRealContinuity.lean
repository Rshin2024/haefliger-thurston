import FactorRealModel
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Pointwise continuity suffices on the low ball

On a compact parameter space, the one-step estimates put the output
in a single compact all-order box. Its topology is detected by point
evaluations. Compact generation gives continuity on the whole low ball.
No differentiable parameter dependence is needed.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Filter Topology
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

omit [DecidableEq I] in
lemma continuous_field : Continuous (field : Jet I → Space I → Space I) := by
  have h : Continuous (fun f : Jet I => f.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  exact continuous_pi (fun x => (read I).continuous.comp ((continuous_eval_const x).comp h))

lemma injective_field : Function.Injective (field : Jet I → Space I → Space I) := by
  intro h k he
  apply Subtype.ext
  funext i
  apply ContinuousMap.ext
  intro x
  exact (congrFun (recover_components h i) x).symm.trans (by
    rw [he,recover_components])

lemma compact_detects {X : Type} [TopologicalSpace X] (F : X → Jet I)
    {B : Set (Jet I)} (hB : IsCompact B) (hb : ∀ x, F x ∈ B)
    (h : ∀ p, Continuous (fun x => field (F x) p)) : Continuous F := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let f : X → B := fun x => ⟨F x,hb x⟩
  let e : B → Space I → Space I := fun x => field x.val
  have he : Continuous e := continuous_field.comp continuous_subtype_val
  have hi : Function.Injective e := injective_field.comp Subtype.val_injective
  have hf : Continuous f := (he.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (continuous_pi h)
  exact continuous_subtype_val.comp hf

omit [DecidableEq I] in
lemma q_continuous (s i : ℕ) : Continuous (q μ s i) :=
  Jets.continuous_homogeneous μ (isCompact_closedBall (0:Space I) 1) (s+i)

variable {μ} {σ : Scale} {F : Jet I → Jet I}
  (b : Bounds σ (q μ σ.s) F)

omit [DecidableEq I] in
lemma output_cap (i : ℕ) (h : Jet I) (hh : q μ σ.s 0 h ≤ b.β) :
    q μ σ.s i (F h) ≤
      σ.outer * σ.expand i * ((1+b.K i*σ.δ^2)*q μ σ.s i h) +
      3*b.K i * (b.K i*σ.δ^2*q μ σ.s i h) + b.K i * b.Y i := by
  apply (b.combine i h hh).trans
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (b.residual i h hh) (mul_nonneg σ.outer_nn (σ.expand_nn i)))
    (mul_le_mul_of_nonneg_left (b.lower i h hh) (mul_nonneg (by norm_num) (b.K0 i)))) le_rfl

omit [DecidableEq I] in
lemma cap_compact {X : Type} [TopologicalSpace X] [CompactSpace X] {f : X → Jet I}
    (hf : Continuous f) (hs : ∀ x, q μ σ.s 0 (f x) ≤ b.β) (i : ℕ) :
    ∃ M : ℝ, ∀ x, q μ σ.s i (F (f x)) ≤ M := by
  let P := fun x =>
    σ.outer * σ.expand i * ((1+b.K i*σ.δ^2)*q μ σ.s i (f x)) +
    3*b.K i * (b.K i*σ.δ^2*q μ σ.s i (f x)) + b.K i * b.Y i
  have hc : Continuous (fun x => q μ σ.s i (f x)) := (q_continuous μ σ.s i).comp hf
  have hp : Continuous P := by unfold P; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_range hp).bddAbove
  exact ⟨M,fun x => (output_cap b i _ (hs x)).trans (hM ⟨x,rfl⟩)⟩

theorem continuity_of_evaluation [Nonempty I]
    (hs : Module.finrank ℝ (Space I) + 2 ≤ 2*σ.s)
    (h : ∀ p, ContinuousOn (fun v => field (F v) p) {v | q μ σ.s 0 v ≤ b.β}) :
    ContinuousOn F {v | q μ σ.s 0 v ≤ b.β} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_from_compactlyGeneratedSpace
  intro X _ _ _ f hf
  let G : X → Jet I := fun x => (f x).val
  have hg : Continuous G := continuous_subtype_val.comp hf
  choose M hm using cap_compact b hg (fun x => (f x).property)
  have hk : IsCompact (box (q μ σ.s) M) :=
    Jets.compact_homogeneous_box μ (curry I) (isCompact_closedBall (0:Space I) 1)
      subset_rfl σ.s hs M
  exact compact_detects (F ∘ G) hk (fun x i => hm i x)
    (fun p => (h p).comp_continuous hg (fun x => (f x).property))

end HaefligerThurston.Factor.Concrete
