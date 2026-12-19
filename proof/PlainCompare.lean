import PlainCompareZero
import SmoothConjecture

/-!
# Agreement with the smooth conjecture

The comparison is by pointed homeomorphism of the actual framed spaces.
Applying it to cubical loops includes degree zero.
-/
noncomputable section
namespace PlainHaefliger
open HaefligerThurston
open scoped Topology unitInterval

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def loops (e : X ≃ₜ Y) (x : X) (i : ℕ) :
    GenLoop (Fin i) X x ≃ₜ GenLoop (Fin i) Y (e x) := by
  refine ((Homeomorph.refl (Fin i → I)).arrowCongr e).subtype ?_
  intro t
  change (∀ u ∈ Cube.boundary (Fin i), t u = x) ↔
    (∀ u ∈ Cube.boundary (Fin i), e (t u) = e x)
  simp only [e.injective.eq_iff]

def onHomotopy (e : X ≃ₜ Y) (x : X) (i : ℕ) :
    HomotopyGroup.Pi i X x ≃ HomotopyGroup.Pi i Y (e x) := by
  let u := loops e x i
  refine Quotient.congr u.toEquiv ?_
  intro a b
  change GenLoop.Homotopic a b ↔ GenLoop.Homotopic (u a) (u b)
  rw [LoopComparison.joined,LoopComparison.joined]
  refine ⟨fun h => h.map u.continuous,fun h => ?_⟩
  simpa only [u.symm_apply_apply] using h.map u.symm.continuous

end

def homotopyEquiv (n i : ℕ) :
    HomotopyGroup.Pi i (Framed n) (basepoint n) ≃
      HomotopyGroup.Pi i (Geometric.Framed n) (Geometric.basepoint n) := by
  rw [← fiber_basepoint]
  exact onHomotopy (fiberHomeo n) (basepoint n) i

theorem answer (h : SmoothConjecture) : Question := by
  intro n i hi
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have ei : i = 0 := by omega
    subst i
    exact Zero.components
  let _ := h n hn i hi
  exact (homotopyEquiv n i).injective.subsingleton

theorem question_iff : Question ↔ SmoothConjecture := by
  refine ⟨?_,answer⟩
  intro h n _ i hi
  let _ := h n i hi
  exact (homotopyEquiv n i).symm.injective.subsingleton

end PlainHaefliger
