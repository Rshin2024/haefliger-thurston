import FactorCompact
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Compactness of all-order bounds on compatible smooth jets

A jet of order k+1 gives the derivative of the order k component by
a fixed continuous linear map D k (currying the first tensor slot).
We prove closedness of the compatibility equations, smoothness, and
compactness from sup bounds on all components. The source can be the
entire Euclidean space and support is constrained by a common set.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets

open Filter Set
open scoped Topology ContDiff NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
  (D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k) (B : Set X)

def sections : Submodule ℝ (∀ k, C(X,V k)) where
  carrier := {h | (∀ k x, HasFDerivAt (h k) (D k (h (k+1) x)) x) ∧
    (∀ k x, x ∉ B → h k x = 0)}
  zero_mem' := by
    constructor
    · intro k x
      simp only [Pi.zero_apply, ContinuousMap.zero_apply, map_zero]
      exact hasFDerivAt_zero x
    · intro k x _; rfl
  add_mem' := by
    intro a b ha hb
    constructor
    · intro k x
      simp only [Pi.add_apply, ContinuousMap.add_apply, map_add]
      exact (ha.1 k x).add (hb.1 k x)
    · intro k x hx
      simp [ha.2 k x hx, hb.2 k x hx]
  smul_mem' := by
    intro c a ha
    constructor
    · intro k x
      simp only [Pi.smul_apply, ContinuousMap.smul_apply, map_smul]
      exact (ha.1 k x).const_smul c
    · intro k x hx
      simp [ha.2 k x hx]

variable {D B}

theorem derivative (h : sections D B) (k : ℕ) (x : X) :
    HasFDerivAt (h.val k) (D k (h.val (k+1) x)) x := h.property.1 k x

theorem supported (h : sections D B) (k : ℕ) (x : X) (hx : x ∉ B) :
    h.val k x = 0 := h.property.2 k x hx

theorem smooth (h : sections D B) (k : ℕ) :
    ContDiff ℝ ∞ (h.val k) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing k with
  | zero => simpa using (h.val k).continuous
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (derivative h k x).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (h.val k) = D k ∘ (h.val (k+1)) := by
      funext x
      exact (derivative h k x).fderiv
    rw [he]
    exact (D k).contDiff.comp (ih (k+1))

variable (D B) [FiniteDimensional ℝ X]

theorem closed_sections : IsClosed (sections D B : Set (∀ k, C(X,V k))) := by
  apply isClosed_of_closure_subset
  intro h hh
  let l := comap (Subtype.val : sections D B → ∀ k, C(X,V k)) (𝓝 h)
  have : NeBot l := mem_closure_iff_comap_neBot.mp hh
  have ht : Tendsto (Subtype.val : sections D B → ∀ k, C(X,V k)) l (𝓝 h) := tendsto_comap
  have he : ∀ k x, Tendsto (fun g : sections D B => g.val k x) l (𝓝 (h k x)) :=
    fun k x => (continuous_eval_const x).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp ht k)
  constructor
  · intro k x
    have hlim := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      (tendsto_pi_nhds.mp ht (k+1))
    have hd := (D k).uniformContinuous.comp_tendstoLocallyUniformly hlim
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun g : sections D B => ⇑(g.val k))
      isOpen_univ hd.tendstoLocallyUniformlyOn
      (fun g y _ => derivative g k y) (fun y _ => he k y) (mem_univ x)
  · intro k x hx
    exact tendsto_nhds_unique (he k x)
      (tendsto_const_nhds.congr (fun g => (supported g k x hx).symm))

variable {D B} [∀ k, FiniteDimensional ℝ (V k)]

omit [FiniteDimensional ℝ X] [∀ k, FiniteDimensional ℝ (V k)] in
/-- The derivative bound at the next level supplies a common Lipschitz
constant on the whole domain. -/
theorem component_lip (h : sections D B) (k : ℕ) (M : ℝ≥0)
    (hb : ∀ x, ‖h.val (k+1) x‖ ≤ M) :
    LipschitzWith (‖D k‖₊ * M) (h.val k) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    (𝕜 := ℝ) (fun x => (derivative h k x).differentiableAt)
  intro x
  rw [(derivative h k x).fderiv]
  exact (D k).le_opNorm_of_le (hb x)

/-- The Sobolev-to-C⁰ estimates at each order are the only size inputs. -/
theorem compact_sections {S : Set (sections D B)} (hs : IsClosed S)
    (hb : ∀ k, ∃ M : ℝ≥0, ∀ h ∈ S, ∀ x, ‖h.val k x‖ ≤ M) :
    IsCompact S := by
  choose M hM using hb
  let Q := fun k => lipBall X (V k) (M k) (‖D k‖₊ * M (k+1))
  have hQ : IsCompact (univ.pi Q) := isCompact_univ_pi fun k =>
    compact_lipBall (M k) (‖D k‖₊ * M (k+1))
  have hc := (closed_sections D B).isClosedEmbedding_subtypeVal.isCompact_preimage hQ
  apply hc.of_isClosed_subset hs
  intro h hh k _
  exact ⟨hM k h hh, component_lip h k _ (hM (k+1) h hh)⟩

end HaefligerThurston.Factor.Jets
