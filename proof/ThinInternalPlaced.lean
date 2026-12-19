import ThinInternalNaturality
import AssemblyPacking

/-!
# Coordinatewise changes of charts on projected families of cycles

Every placement homomorphism takes the original and transformed
bounded families to the same class once the internal action on
simultaneous homology is trivial.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid AffinePlot Placement.Linear

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {φ : I → Spatial (D × P)} {p : ℕ}
  {X : Type} [AddCommGroup X] {Y : Assembly.Complex X}

namespace Motion

variable (h : Motion a φ)

def projected (h : Motion a φ) :
    Assembly.ChainMap (slots a D P).Q (slots a D P).Q where
  f := Assembly.coord (fun i => (φ i).ordinaryMap.linear)
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨_,h.simplices.grade hz,funext fun i => h.slot_chain i z⟩
  commute _ z _ := funext fun i => (φ i).ordinaryMap.commute (z i)

lemma projected_at (x : I → (ordinary (D × P)).A) (i : I) :
    h.projected.f x i = (φ i).ordinaryMap.linear (x i) := rfl

theorem project_compat (z : (family a D P).complex.H p) :
    h.projected.map p ((slots a D P).project.map p z) =
      (slots a D P).project.map p (h.simplices.chain.map p z) := by
  obtain ⟨v,rfl⟩ := (family a D P).complex.cls_surj _ z
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((slots a D P).Q.cls p) (Subtype.ext (funext fun i => (h.slot_chain i v.val).symm))

theorem projected_identity (h₀ : ∀ z, h.simplices.chain.map p z = z)
    (x : (slots a D P).Q.H p) : h.projected.map p x = x := by
  obtain ⟨z,rfl⟩ := (slots a D P).project_surjective p x
  exact (h.project_compat z).trans (congrArg ((slots a D P).project.map p) (h₀ z))

theorem placed (h₀ : ∀ z, h.simplices.chain.map p z = z)
    (K : Assembly.Packing (slots a D P) Y p) (x : (slots a D P).Q.H p) :
    K.value (h.projected.map p x) = K.value x :=
  congrArg K.value (h.projected_identity h₀ x)

end Motion

namespace Passive

variable {u : I → ℝ → Equiv.Perm P} (h : Passive a u) [Nontrivial D]

theorem placed (low : ∀ b : Weight I, Lower b D P (p+1))
    (K : Assembly.Packing (slots a D P) Y (p+1)) (x : (slots a D P).Q.H (p+1)) :
    K.value ((h.motion D).projected.map (p+1) x) = K.value x :=
  (h.motion D).placed (h.smooth_invariance low) K x

theorem placed_two (K : Assembly.Packing (slots a D P) Y 2) (x : (slots a D P).Q.H 2) :
    K.value ((h.motion D).projected.map 2 x) = K.value x :=
  (h.motion D).placed h.smooth_two K x

end Passive
end HaefligerThurston.ThinArray.Internal
