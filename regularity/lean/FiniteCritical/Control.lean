import FiniteCritical.Calculus
import FiniteCritical.CriticalShiftCore

/-! # Uniform finite-order support and jet bounds for actual permutations -/
noncomputable section
namespace Critical

open Equiv Metric
open FiniteOrderTools.Rapid
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine finite-order diffeomorphism with controlled support and
forward displacement. Inverse bounds follow separately for small a. -/
structure Small (r : ℕ) (R a : ℝ) (f : Perm E) : Prop where
  supp : Shift.Supported (closedBall (0 : E) R) f
  regular : ContDiff ℝ r (f : E → E)
  back : ContDiff ℝ r (f.symm : E → E)
  size : Size ((f : E → E) - id) r a

/-- A fixed smooth compactly supported diffeomorphism. -/
structure Actor (R : ℝ) (f : Perm E) : Prop where
  supp : Shift.Supported (closedBall (0 : E) R) f
  regular : ContDiff ℝ ∞ (f : E → E)
  back : ContDiff ℝ ∞ (f.symm : E → E)

variable {r : ℕ} {R R' a b : ℝ} {f g : Perm E}

lemma Shift.Supported.mono {X : Type*} {S D : Set X} {u : Perm X}
    (h : Shift.Supported S u) (e : S ⊆ D) : Shift.Supported D u :=
  fun x hx => h x (fun h' => hx (e h'))

lemma Actor.mono (h : Actor R f) (hr : R ≤ R') : Actor R' f :=
  ⟨h.supp.mono (closedBall_subset_closedBall hr),h.regular,h.back⟩

lemma Actor.inv (h : Actor R f) : Actor R f⁻¹ :=
  ⟨h.supp.inv,h.back,h.regular⟩

lemma Small.mono (h : Small r R a f) (hr : R ≤ R') (ha : a ≤ b) : Small r R' b f :=
  ⟨h.supp.mono (closedBall_subset_closedBall hr),h.regular,h.back,
    Calculus.size_mono h.size le_rfl ha⟩

lemma Small.nonneg (h : Small r R a f) : 0 ≤ a :=
  Calculus.size_nonneg h.size

lemma Small.mul (h : Small r R a f) (k : Small r R b g) (hb : b ≤ 1) :
    Small r R (b + a * (1 + Calculus.cost r * b)) (f*g) :=
  ⟨h.supp.mul k.supp,h.regular.comp k.regular,k.back.comp h.back,
    Calculus.product (u:=(f:E → E)) (v:=(g:E → E)) h.regular k.regular h.size k.size hb⟩

lemma Small.inv (h : Small r R a f) (ha : 2 * Calculus.cost r * a ≤ 1) :
    Small r R (2 * Calculus.cost r * a) f⁻¹ :=
  ⟨h.supp.inv,h.back,h.regular,
    Calculus.inverse h.regular h.back f.apply_symm_apply h.size ha⟩

end Critical
