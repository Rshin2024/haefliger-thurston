import FiniteCritical.HurBox
import FiniteCritical.HurBoxEquiv

/-! # Based simplices and the additive notation for homotopy groups -/
noncomputable section
namespace HTFamily.M
open FiniteOrderTools.Hur
open scoped Topology unitInterval

abbrev BasedSimplex (k : ℕ) {Y : Type} [TopologicalSpace Y] (y : Y) :=
  {f : C(S k,Y) // Based y f}

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

def classOf (f : BasedSimplex k y) : Additive (π_ k Y y) :=
  Additive.ofMul (Quotient.mk' (loop f.property))

def still (k : ℕ) {Y : Type} [TopologicalSpace Y] (y : Y) : BasedSimplex k y :=
  ⟨ContinuousMap.const _ y, fun _ _ => rfl⟩

theorem classOf_onto (y : Y) : Function.Surjective (classOf (k := k) (y := y)) := by
  intro z
  change ∃ f : BasedSimplex k y, Quotient.mk' (loop f.property) = Additive.toMul z
  obtain ⟨g, hg⟩ := Quotient.exists_rep (Additive.toMul z)
  obtain ⟨f, hf, rfl⟩ := present g
  exact ⟨⟨f, hf⟩, hg⟩

theorem classOf_eq {f g : BasedSimplex k y} :
    classOf f = classOf g ↔ ∃ H : C(I × S k,Y),
      (∀ t, H (0,t) = f.val t) ∧ (∀ t, H (1,t) = g.val t) ∧
      ∀ r t, Rim t → H (r,t) = y := by
  change Quotient.mk' (loop f.property) = Quotient.mk' (loop g.property) ↔ _
  exact Quotient.eq.trans (Sticks.homotopic_iff f.property g.property)

theorem classOf_still [NeZero k] {y : Y} : classOf (still k y) = 0 := by
  rfl

/-- In mathlib's multiplication convention the second loop is the left factor. -/
theorem classOf_trans {a b f : BasedSimplex (k+1) y}
    (h : loop f.property = GenLoop.transAt (Fin.last k) (loop a.property) (loop b.property)) :
    classOf f = classOf b + classOf a := by
  have e := HomotopyGroup.mul_spec (i := Fin.last k)
    (p := loop b.property) (q := loop a.property)
  rw [← h] at e
  exact congrArg Additive.ofMul e.symm

end HTFamily.M
