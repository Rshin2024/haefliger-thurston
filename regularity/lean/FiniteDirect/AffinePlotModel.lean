import FiniteDirect.AffinePlotSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Compact smooth plots modulo constant right translation

Values on the closed simplex are the data. The extension to an open
neighborhood is existential, so choices off the simplex never affect
the chain. We use the unique representative equal to the identity at
the last vertex. The simplicial chains below will keep degeneracies.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff

variable {m n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Admits (f : Point n → Diff E) : Prop :=
  ∃ F : Param n → Diff E, Regular (domain n) F ∧ ∀ t : Point n, F t.val = f t

lemma Admits.constant (g : Diff E) : Admits (fun _ : Point n => g) :=
  ⟨_,Regular.constant _ g,fun _ => rfl⟩

lemma Admits.right {f : Point n → Diff E} (h : Admits f) (g : Diff E) :
    Admits (fun t => f t * g) := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨_,hF.mul (Regular.constant _ g),fun t => congrArg (· * g) (he t)⟩

lemma Admits.pull {f : Point n → Diff E} (h : Admits f) (v : Fin (m+1) → Point n) :
    Admits (fun t => f (bary v t)) := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨_,hF.precomp (interpolate v).contDiff (interpolate_mem v),fun t => he (bary v t)⟩

/-- One smooth simplex in the quotient by constant right translation. -/
structure Plot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  val : Point n → Diff E
  smooth : Admits val
  based : val (last n) = 1

namespace Plot

@[ext] lemma ext {σ τ : Plot E n} (h : ∀ t, σ.val t = τ.val t) : σ = τ := by
  cases σ
  cases τ
  congr
  exact funext h

lemma ext_smul {σ τ : Plot E n} (h : ∀ t (x : E), σ.val t • x = τ.val t • x) : σ = τ :=
  ext fun t => FaithfulSMul.eq_of_smul_eq_smul (α:=E) (h t)

def normalize (f : Point n → Diff E) (h : Admits f) : Plot E n where
  val t := f t * (f (last n))⁻¹
  smooth := h.right _
  based := mul_inv_cancel _

lemma normalized (σ : Plot E n) : normalize σ.val σ.smooth = σ := by
  apply ext
  intro t
  change σ.val t * (σ.val (last n))⁻¹ = _
  rw [σ.based,inv_one,mul_one]

lemma normalize_eq {f g : Point n → Diff E} (a : Admits f) (b : Admits g) :
    normalize f a = normalize g b ↔ ∃ u : Diff E, ∀ t, f t = g t * u := by
  constructor
  · intro e
    refine ⟨(g (last n))⁻¹ * f (last n),?_⟩
    intro t
    have h : f t * (f (last n))⁻¹ = g t * (g (last n))⁻¹ :=
      congrArg (fun σ : Plot E n => σ.val t) e
    rw [← mul_assoc,← h,inv_mul_cancel_right]
  · rintro ⟨u,he⟩
    apply ext
    intro t
    change f t * (f (last n))⁻¹ = g t * (g (last n))⁻¹
    rw [he,he,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

def constant : Plot E n := normalize (fun _ => 1) (Admits.constant _)

lemma support (σ : Plot E n) : ∃ b : ℕ, ∀ t, Inside (σ.val t).val b := by
  obtain ⟨F,⟨r,U,_,hs,hk,_⟩,he⟩ := σ.smooth
  obtain ⟨b,hb⟩ := exists_nat_ge r
  refine ⟨b,?_⟩
  intro t x hx
  rw [← he]
  exact hk _ (hs t.property) x (hb.trans_lt hx)

theorem extension [FiniteDimensional ℝ E] (σ : Plot E n) :
    ∃ (F : Param n → Diff E) (r : ℝ) (U : Set (Param n)),
      IsOpen U ∧ domain n ⊆ U ∧ (∀ t : Point n, F t.val = σ.val t) ∧
      (∀ p ∈ U, Inside (F p).val r ∧ Inside ((F p)⁻¹).val r) ∧
      ContDiffOn ℝ ∞ (applyFamily F) (U ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (applyFamily (fun p => (F p)⁻¹)) (U ×ˢ univ) := by
  obtain ⟨F,⟨r,U,ho,hs,hk,hc⟩,he⟩ := σ.smooth
  exact ⟨F,r,U,ho,hs,he,fun p hp => ⟨hk p hp,(hk p hp).inv⟩,
    fun z hz => (hc z hz.1).contDiffWithinAt,
    fun z hz => (inverse_smooth (q:=z) (hc _ hz.1)).contDiffWithinAt⟩

def pull (σ : Plot E n) (v : Fin (m+1) → Point n) : Plot E m :=
  normalize _ (σ.smooth.pull v)

lemma pull_apply (σ : Plot E n) (v : Fin (m+1) → Point n) (t : Point m) :
    (σ.pull v).val t = σ.val (bary v t) * (σ.val (v (Fin.last m)))⁻¹ := by
  change σ.val (bary v t) * (σ.val (bary v (corner (Fin.last m))))⁻¹ = _
  rw [bary_corner]

lemma pull_ratio (σ : Plot E n) (v : Fin (m+1) → Point n) (t u : Point m) :
    (σ.pull v).val t * ((σ.pull v).val u)⁻¹ =
      σ.val (bary v t) * (σ.val (bary v u))⁻¹ := by
  rw [pull_apply,pull_apply,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]

lemma pull_comp (σ : Plot E n) (v : Fin (m+1) → Point n) (w : Fin (k+1) → Point m) :
    (σ.pull v).pull w = σ.pull (fun i => bary v (w i)) := by
  apply ext
  intro t
  rw [pull_apply,pull_ratio,pull_apply,bary_comp]

@[simp] lemma pull_identity (σ : Plot E n) : σ.pull corner = σ := by
  apply ext
  intro t
  rw [pull_apply,bary_identity,show σ.val (corner (Fin.last n)) = 1 from σ.based,inv_one,mul_one]

def face (σ : Plot E (n+1)) (i : Fin (n+2)) := σ.pull (facePoints i)

lemma face_pull (σ : Plot E n) (v : Fin (m+2) → Point n) (i : Fin (m+2)) :
    (σ.pull v).face i = σ.pull (fun j => v (i.succAbove j)) := by
  rw [face,pull_comp]
  simp only [facePoints,bary_corner]

lemma face_vertex (σ : Plot E (n+1)) (i : Fin (n+2)) (j : Fin (n+1)) :
    (σ.face i).val (corner j) =
      σ.val (corner (i.succAbove j)) * (σ.val (corner (i.succAbove (Fin.last n))))⁻¹ := by
  rw [face,pull_apply,bary_corner]
  rfl

end Plot
end FiniteOrderTools.AffinePlot
