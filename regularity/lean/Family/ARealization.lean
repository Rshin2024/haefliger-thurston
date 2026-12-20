import Family.ADot
import Mathlib.Analysis.Normed.Module.Completion

/-! The real tensor pairing gives a seminorm. Its metric completion identifies
null probes and gives the Hilbert space used for orthogonal projection. -/

noncomputable section
namespace HTFamily.A
open UniformSpace

structure Witness (d : ℕ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  data : Realization d H

section Completion

variable {M : Type} [SeminormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- Real polarization in the completion agrees with the given pairing on
the dense image, even when the original seminorm has a kernel. -/
private def polar (x y : Completion M) : ℝ :=
  (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖ - ‖x-y‖ * ‖x-y‖) / 2

private theorem polar_coe (x y : M) :
    polar (x : Completion M) (y : Completion M) = inner ℝ x y := by
  rw [polar, ← Completion.coe_sub, Completion.norm_coe, Completion.norm_coe,
    Completion.norm_coe]
  exact (real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two x y).symm

omit [InnerProductSpace ℝ M] in
private theorem polar_continuous {X : Type} [TopologicalSpace X]
    {f g : X → Completion M} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => polar (f x) (g x)) :=
  (((hf.norm.mul hf.norm).add (hg.norm.mul hg.norm)).sub
    ((hf.sub hg).norm.mul (hf.sub hg).norm)).div_const 2

private lemma polar_add (x y z : Completion M) :
    polar (x+y) z = polar x z + polar y z := by
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
    apply isClosed_eq
    · exact polar_continuous (by fun_prop) (by fun_prop)
    · exact (polar_continuous (by fun_prop) (by fun_prop)).add
        (polar_continuous (by fun_prop) (by fun_prop))
  | ih a b c => rw [← Completion.coe_add, polar_coe, polar_coe, polar_coe, inner_add_left]

private lemma polar_smul (x y : Completion M) (c : ℝ) :
    polar (c • x) y = c * polar x y := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    apply isClosed_eq
    · exact polar_continuous (continuous_fst.const_smul c) continuous_snd
    · exact continuous_const.mul (polar_continuous continuous_fst continuous_snd)
  | ih a b => rw [← Completion.coe_smul, polar_coe, polar_coe, real_inner_smul_left]

@[instance_reducible]
private def completedInner : InnerProductSpace ℝ (Completion M) where
  inner := polar
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = polar x x
    simp only [polar, sub_self, norm_zero]
    ring
  conj_inner_symm x y := by
    change polar y x = polar x y
    rw [polar, polar, norm_sub_rev, add_comm]
  add_left := polar_add
  smul_left := polar_smul

end Completion

/-- Work over the abstract module before specializing to probes. This
ensures we use the uniform structure of the pairing throughout. -/
private theorem completeProbes {d : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M]
    (core : PreInnerProductSpace.Core ℝ M) (lift : Probe d → M)
    (ha : ∀ {u v}, good u → good v → lift (u+v) = lift u + lift v)
    (hs : ∀ {u}, good u → ∀ c : ℝ, lift (c • u) = c • lift u)
    (hi : ∀ {u v}, good u → good v → core.inner (lift u) (lift v) = tdot u v) :
    Nonempty (Witness d) := by
  let : PreInnerProductSpace.Core ℝ M := core
  let : SeminormedAddCommGroup M := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ M := InnerProductSpace.ofCore core
  let : InnerProductSpace ℝ (Completion M) := completedInner
  refine ⟨{ H := Completion M, data := {
    z := fun u => (lift u : Completion M)
    add := ?_
    smul := ?_
    inner := ?_
  }}⟩
  · intro u v hu hv
    rw [ha hu hv, Completion.coe_add]
  · intro u hu c
    rw [hs hu c, Completion.coe_smul]
  · intro u v hu hv
    exact (polar_coe (lift u) (lift v)).trans (hi hu hv)

variable {d : ℕ}

@[instance_reducible]
private def probeCore (d : ℕ) : PreInnerProductSpace.Core ℝ (goodSpace d) where
  inner x y := tdot x.val y.val
  conj_inner_symm x y := tdot_symm y.val x.val
  re_inner_nonneg x := tdot_nonneg x.property
  add_left x y z := tdot_add x.property y.property z.property
  smul_left x y r := tdot_smul x.property y.property r

private def toGood (U : Probe d) : goodSpace d := by
  classical
  exact if h : good U then ⟨U,h⟩ else 0

private lemma toGood_val {U : Probe d} (h : good U) : (toGood U).val = U := by
  simp [toGood, h]

/-- The tensor ultralimit pairing is realized in a complete real inner product space. -/
theorem realized (d : ℕ) [NeZero d] : Nonempty (Witness d) := by
  refine completeProbes (probeCore d) toGood ?_ ?_ ?_
  · intro U V hu hv
    apply Subtype.ext
    rw [toGood_val (hu.add hv), Submodule.coe_add, toGood_val hu, toGood_val hv]
  · intro U hu c
    apply Subtype.ext
    rw [toGood_val (hu.smul c), Submodule.coe_smul_of_tower, toGood_val hu]
  · intro U V hu hv
    change tdot (toGood U).val (toGood V).val = _
    rw [toGood_val hu, toGood_val hv]

end HTFamily.A
