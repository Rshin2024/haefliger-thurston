import Uniform.Question
import FiniteDirect.PlainQuestion
import PlainQuestion

/-!
# Specializing one germ space at a finite order and at infinity

All chart conditions, arrow equivalences and nerves agree by reduction.
The realizations use the same face identifications, implemented by
separately named inductive relations. Replacing one by another is an
explicit homeomorphism. Both endpoint equations on paths are preserved.
-/

noncomputable section
namespace RegularityProfile
open scoped Topology unitInterval ContDiff

namespace Compare
variable {X : Type} [TopologicalSpace X] {R S : X → X → Prop}

def change (h : ∀ a b, R a b ↔ S a b) : Quot R ≃ₜ Quot S where
  toFun := Quot.lift (Quot.mk S) (fun a b q => Quot.sound ((h a b).mp q))
  invFun := Quot.lift (Quot.mk R) (fun a b q => Quot.sound ((h a b).mpr q))
  left_inv x := by induction x using Quot.ind with | mk _ => rfl
  right_inv x := by induction x using Quot.ind with | mk _ => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

variable {N : ℕ → Type} [∀ k, TopologicalSpace (N k)]
  (f : ∀ k, V (k+1) → N (k+1) → N k)

def infinity : Quot (Face f) ≃ₜ Quot (PlainHaefliger.Face f) := by
  apply change
  intro a b
  constructor
  · intro h
    cases h with | glue i t x => exact .glue i t x
  · intro h
    cases h with | glue i t x => exact .glue i t x

def ordinary : Quot (Face f) ≃ₜ Quot (PlainFiniteHaefliger.Face f) := by
  apply change
  intro a b
  constructor
  · intro h
    cases h with | glue i t x => exact .glue i t x
  · intro h
    cases h with | glue i t x => exact .glue i t x

end Compare

def smoothGerms (n : ℕ) : @BGamma smooth n ≃ₜ PlainHaefliger.BGamma n :=
  Compare.infinity (@germFace smooth n)

def finiteGerms (d n : ℕ) :
    @BGamma (finite d) n ≃ₜ @PlainFiniteHaefliger.BGamma ⟨d⟩ n :=
  Compare.ordinary (@germFace (finite d) n)

def smoothLinear (n : ℕ) : BGL n ≃ₜ PlainHaefliger.BGL n :=
  Compare.infinity (linearFace n)

def finiteLinear (n : ℕ) : BGL n ≃ₜ PlainFiniteHaefliger.BGL n :=
  Compare.ordinary (linearFace n)

theorem smooth_square (n : ℕ) (b : @BGamma smooth n) :
    smoothLinear n (@normal smooth n b) = PlainHaefliger.normal n (smoothGerms n b) := by
  induction b using Quot.ind with
  | mk _ => rfl

theorem finite_square (d n : ℕ) (b : @BGamma (finite d) n) :
    finiteLinear n (@normal (finite d) n b) =
      @PlainFiniteHaefliger.normal ⟨d⟩ n (finiteGerms d n b) := by
  induction b using Quot.ind with
  | mk _ => rfl

theorem smooth_vertex (n : ℕ) :
    smoothLinear n (vertex n) = PlainHaefliger.vertex n := rfl

theorem finite_vertex (n : ℕ) :
    finiteLinear n (vertex n) = PlainFiniteHaefliger.vertex n := rfl

def atTopFiber (n : ℕ) : @Framed smooth n ≃ₜ PlainHaefliger.Framed n := by
  refine ((smoothGerms n).prodCongr
    ((Homeomorph.refl I).arrowCongr (smoothLinear n))).subtype ?_
  intro z
  change z.2 0 = @normal smooth n z.1 ∧ z.2 1 = vertex n ↔
    smoothLinear n (z.2 0) = PlainHaefliger.normal n (smoothGerms n z.1) ∧
    smoothLinear n (z.2 1) = PlainHaefliger.vertex n
  rw [← smooth_square, ← smooth_vertex, (smoothLinear n).injective.eq_iff,
    (smoothLinear n).injective.eq_iff]

def atFiniteFiber (d n : ℕ) :
    @Framed (finite d) n ≃ₜ @PlainFiniteHaefliger.Framed ⟨d⟩ n := by
  refine ((finiteGerms d n).prodCongr
    ((Homeomorph.refl I).arrowCongr (finiteLinear n))).subtype ?_
  intro z
  change z.2 0 = @normal (finite d) n z.1 ∧ z.2 1 = vertex n ↔
    finiteLinear n (z.2 0) =
      @PlainFiniteHaefliger.normal ⟨d⟩ n (finiteGerms d n z.1) ∧
    finiteLinear n (z.2 1) = PlainFiniteHaefliger.vertex n
  rw [← finite_square, ← finite_vertex, (finiteLinear n).injective.eq_iff,
    (finiteLinear n).injective.eq_iff]

theorem atTop_origin (n : ℕ) :
    atTopFiber n (@basepoint smooth n) = PlainHaefliger.basepoint n := by
  exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))

theorem atFinite_origin (d n : ℕ) :
    atFiniteFiber d n (@basepoint (finite d) n) = @PlainFiniteHaefliger.basepoint ⟨d⟩ n := by
  exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))

#print axioms atFinite_origin
#print axioms atTop_origin
end RegularityProfile
