import FiniteCritical.LoopShift
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! A homeomorphism acts on cubical homotopy groups by postcomposition. -/
noncomputable section
namespace HTFamily.M
open FiniteOrderTools
open scoped Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def homeoLoops (k : ℕ) (e : X ≃ₜ Y) (x : X) :
    GenLoop (Fin k) X x ≃ₜ GenLoop (Fin k) Y (e x) := by
  refine ((Homeomorph.refl (Fin k → I)).arrowCongr e).subtype ?_
  intro t
  change (∀ u ∈ Cube.boundary (Fin k), t u = x) ↔
    (∀ u ∈ Cube.boundary (Fin k), e (t u) = e x)
  simp only [e.injective.eq_iff]

private lemma homeoLoops_apply {k : ℕ} (e : X ≃ₜ Y) (x : X)
    (f : GenLoop (Fin k) X x) (t : Fin k → I) :
    homeoLoops k e x f t = e (f t) := rfl

private lemma homeoLoops_transAt {k : ℕ} (e : X ≃ₜ Y) (x : X)
    (i : Fin k) (f g : GenLoop (Fin k) X x) :
    homeoLoops k e x (GenLoop.transAt i f g) =
      GenLoop.transAt i (homeoLoops k e x f) (homeoLoops k e x g) := by
  apply GenLoop.ext
  intro t
  simp only [homeoLoops_apply, GenLoop.transAt, GenLoop.coe_copy]
  split <;> rfl

/-- Postcomposition preserves the group operation in every positive degree. -/
def pi_homeo_mul (k : ℕ) [NeZero k] (e : X ≃ₜ Y) (x : X) :
    π_ k X x ≃* π_ k Y (e x) := by
  let u := homeoLoops k e x
  let q : π_ k X x ≃ π_ k Y (e x) := by
    refine Quotient.congr u.toEquiv ?_
    intro a b
    change GenLoop.Homotopic a b ↔ GenLoop.Homotopic (u a) (u b)
    rw [LoopComparison.joined, LoopComparison.joined]
    refine ⟨fun h => h.map u.continuous, fun h => ?_⟩
    simpa only [u.symm_apply_apply] using h.map u.symm.continuous
  refine { toEquiv := q, map_mul' := ?_ }
  rintro ⟨a⟩ ⟨b⟩
  have h := HomotopyGroup.mul_spec (i := (0 : Fin k)) (p := a) (q := b)
  have h' := HomotopyGroup.mul_spec (i := (0 : Fin k)) (p := u a) (q := u b)
  refine (congrArg q h).trans (Eq.trans ?_ h'.symm)
  exact congrArg Quotient.mk' (homeoLoops_transAt e x 0 b a)

/-- Additive form of the comparison in degrees at least two. -/
def pi_homeo (m : ℕ) (e : X ≃ₜ Y) (x : X) :
    Additive (π_ (m+2) X x) ≃+ Additive (π_ (m+2) Y (e x)) :=
  MulEquiv.toAdditive (pi_homeo_mul (m+2) e x)

end HTFamily.M
