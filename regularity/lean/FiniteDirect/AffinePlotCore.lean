import FiniteDirect.RapidGauge
import FiniteDirect.RapidScale
import FiniteCritical.FactorLocal
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-!
# Smooth compactly supported families of diffeomorphisms

The family is defined on an open neighborhood of the parameter set.
The inverse function theorem gives joint smoothness of the inverse
using the actual inverse of each parameter slice.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff

variable {P Q E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def applyFamily (F : P → Diff E) (z : P × E) : E := F z.1 • z.2

def totalMap (F : P → Diff E) : Equiv.Perm (P × E) where
  toFun z := (z.1,F z.1 • z.2)
  invFun z := (z.1,(F z.1)⁻¹ • z.2)
  left_inv := by intro z; dsimp only; rw [inv_smul_smul]
  right_inv := by intro z; dsimp only; rw [smul_inv_smul]

/-- Smooth on an open neighborhood and uniformly supported there. -/
def Regular (S : Set P) (F : P → Diff E) : Prop :=
  ∃ (r : ℝ) (U : Set P), IsOpen U ∧ S ⊆ U ∧
    (∀ p ∈ U, Inside (F p).val r) ∧
    ∀ z : P × E, z.1 ∈ U → ContDiffAt ℝ ∞ (applyFamily F) z

variable {F : P → Diff E} {S : Set P}

lemma total_injective_deriv {z : P × E} (h : ContDiffAt ℝ ∞ (applyFamily F) z) :
    Function.Injective (fderiv ℝ (totalMap F) z) := by
  let A := fderiv ℝ (totalMap F) z
  have hs : ContDiffAt ℝ ∞ (⇑(totalMap F)) z := contDiffAt_fst.prodMk h
  have hd : HasFDerivAt (⇑(totalMap F)) A z :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have h₁ : ∀ v, (A v).1 = v.1 :=
    fun v => DFunLike.congr_fun (hd.fst.unique hasFDerivAt_fst) v
  have h₂ := hd.snd.comp z.2 (f := fun x => (z.1,x)) (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)
  have hg := ((smooth (F z.1)⁻¹).differentiable (by simp) (F z.1 • z.2)).hasFDerivAt
  have h₃ := hg.comp z.2 h₂
  have he : act (F z.1)⁻¹ ∘ (fun x : E => F z.1 • x) = id := by
    funext x
    exact inv_smul_smul _ _
  rw [he] at h₃
  refine (injective_iff_map_eq_zero A).mpr ?_
  rintro ⟨p,x⟩ hv
  have hp : p = 0 := (h₁ (p,x)).symm.trans (congrArg Prod.fst hv)
  subst p
  have hl := DFunLike.congr_fun (h₃.unique (hasFDerivAt_id _)) x
  change fderiv ℝ (act (F z.1)⁻¹) (F z.1 • z.2) (A (0,x)).2 = x at hl
  rw [hv,Prod.snd_zero,map_zero] at hl
  exact Prod.ext rfl hl.symm

theorem inverse_smooth [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    {q : P × E} (h : ContDiffAt ℝ ∞ (applyFamily F) ((totalMap F).symm q)) :
    ContDiffAt ℝ ∞ (applyFamily (fun p => (F p)⁻¹)) q := by
  let e := totalMap F
  obtain ⟨z,rfl⟩ := e.surjective q
  change ContDiffAt ℝ ∞ (applyFamily F) (e.symm (e z)) at h
  rw [e.symm_apply_apply] at h
  let A := (fderiv ℝ e z).toLinearMap
  have hi : Function.Injective A := total_injective_deriv h
  have hb : Function.Bijective A := ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let L := (LinearEquiv.ofBijective A hb).toContinuousLinearEquiv
  have hs : ContDiffAt ℝ ∞ (⇑e) z := contDiffAt_fst.prodMk h
  have hL : HasFDerivAt (⇑e) (L : (P × E) →L[ℝ] (P × E)) z :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have he : ContDiffAt ℝ ∞ (⇑e.symm) (e z) := by
    apply (hs.to_localInverse hL hn).congr_of_eventuallyEq
    exact (hs.hasStrictFDerivAt' hL hn).localInverse_unique
      (g := ⇑e.symm) (Eventually.of_forall e.symm_apply_apply)
  exact he.snd

lemma Regular.inverse [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] (h : Regular S F) :
    Regular S (fun p => (F p)⁻¹) := by
  obtain ⟨r,U,ho,hu,hk,hs⟩ := h
  exact ⟨r,U,ho,hu,fun p hp => (hk p hp).inv,fun z hz => inverse_smooth (hs _ hz)⟩

lemma Regular.constant (S : Set P) (g : Diff E) : Regular S (fun _ => g) := by
  obtain ⟨r,hr⟩ := Rapid.support g
  exact ⟨r,univ,isOpen_univ,subset_univ _,fun _ _ => hr,fun _ _ =>
    ((smooth g).comp contDiff_snd).contDiffAt⟩

lemma Regular.precomp (h : Regular S F) {T : Set Q} {f : Q → P}
    (hf : ContDiff ℝ ∞ f) (hs : MapsTo f T S) : Regular T (F ∘ f) := by
  obtain ⟨r,U,ho,hu,hk,hc⟩ := h
  refine ⟨r,f ⁻¹' U,ho.preimage hf.continuous,fun _ hx => hu (hs hx),
    fun x hx => hk _ hx,?_⟩
  intro z hz
  exact (hc (f z.1,z.2) hz).comp z (((hf.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)

lemma Regular.mul {G : P → Diff E} (h : Regular S F) (k : Regular S G) :
    Regular S (fun p => F p * G p) := by
  obtain ⟨r,U,ho,hu,hk,hc⟩ := h
  obtain ⟨s,V,ho',hv,hl,hd⟩ := k
  refine ⟨max r s,U ∩ V,ho.inter ho',subset_inter hu hv,
    fun x hx => (hk x hx.1).mul (hl x hx.2),?_⟩
  intro z hz
  have he := (hc (z.1,applyFamily G z) hz.1).comp z (contDiffAt_fst.prodMk (hd _ hz.2))
  exact he

lemma Regular.at_point (h : Regular S F) {z : P × E} (hz : z.1 ∈ S) :
    ContDiffAt ℝ ∞ (applyFamily F) z := by
  obtain ⟨_,_,_,hu,_,hs⟩ := h
  exact hs z (hu hz)

end FiniteOrderTools.AffinePlot
