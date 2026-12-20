import FiniteCritical.HurCycleCore
import FiniteCritical.HurFaces

/-!
# Testing a based simplex with an abelian singular cocycle

The difference from the constant simplex has zero differential, also
in even degree, since all of its faces cancel separately.
-/

noncomputable section
namespace FiniteOrderTools.Hur
open CategoryTheory CategoryTheory.Limits Simplicial

variable {Y A : Type} [TopologicalSpace Y] [AddCommGroup A] {k : ℕ}

lemma test_cocycle (hk : 0 < k) (y : Y) (w : C(S k,Y) → A)
    (hc : w (ContinuousMap.const _ y) = 0)
    (he : ∀ f : C(S (k+1),Y), ∑ i : Fin (k+2), (-1 : ℤ)^i.val • w (face i f) = 0)
    (h : IsZero ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) k))
    {g : C(S k,Y)} (hg : Based y g) : w g = 0 := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ k =>
    let X := TopCat.toSSet.obj (TopCat.of Y)
    let read (j : ℕ) : X _⦋j⦌ ≃ C(S j,Y) := (TopCat.of Y).toSSetObjEquiv _
    let v := fun x : X _⦋k+1⦌ => w (read (k+1) x)
    let c : C(S (k+1),Y) := ContinuousMap.const _ y
    have a : ∀ z : X _⦋k+2⦌, ∑ i : Fin (k+3), (-1:ℤ)^i.val • v (X.δ i z) = 0 :=
      fun z => he (read _ z)
    have e (i : Fin (k+2)) :
        X.δ i ((read _).symm g) = X.δ i ((read _).symm c) := by
      apply (read k).injective
      apply ContinuousMap.ext
      intro t
      exact hg (insert i t) ⟨i,insert_zero i t⟩
    exact (Cycle.equal_values v a h e).trans hc

end FiniteOrderTools.Hur
