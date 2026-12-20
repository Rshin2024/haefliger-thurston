import FiniteDirect.JointFine
import FiniteDirect.JointPrism

/-!
# First integral homology of jointly C^r transports

The local-generation hypothesis concerns C^r diffeomorphisms. The
simplicial homology conclusion uses genuine C^r dependence in the
spatial and simplex variables together, including at simplex faces.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport

open CategoryTheory CategoryTheory.Limits Equiv
open FiniteDirect Critical

variable {n : ℕ} [NeZero n]

namespace JointOne

variable {M : Type*} [AddCommGroup M] {f : Simplex n 1 → M} {ε R : ℝ}

theorem fine_zero (hf : TriangleLaw f) (he : ε ≤ 1/4)
    (hk : ∀ g, Small order R ε g → score f g = 0)
    (k : ℕ) (z : Simplex n 1) (h : Fine z R ε k) : f z = 0 := by
  induction k generalizing z with
  | zero =>
    rw [straight hf (fun t => (h.all t).mono le_rfl he)]
    exact hk _ (h.all _)
  | succ k ih =>
    rw [split hf z, ih _ (h.child 0 (.inl rfl)), ih _ (h.child 2 (.inr rfl)),add_zero]

theorem edge_zero (gen : FixedLocal (E n) order) (hf : TriangleLaw f) (z : Simplex n 1) :
    f z = 0 := by
  obtain ⟨R,hR⟩ := z.property.support
  obtain ⟨ε,hε,hk⟩ := (score_add hf).threshold gen R
  obtain ⟨k,h⟩ := reaches z hR (lt_min hε (by norm_num : (0:ℝ) < 1/4))
  exact fine_zero hf (min_le_right _ _) (fun g hg => hk g
    (hg.mono le_rfl (min_le_left _ _))) k z h

end JointOne

theorem homology_one (gen : FixedLocal (E n) order) :
    IsZero ((simplicial n).homology (ModuleCat.of ℤ ℤ) 1) := by
  apply H1_of_triangle
  intro M inst f hf x
  exact JointOne.edge_zero gen hf x

theorem vanishing_one (n : ℕ) (hn : 0 < n) (gen : FixedLocal (E n) order) :
    IsZero ((simplicial n).homology (ModuleCat.of ℤ ℤ) 1) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact homology_one gen

end FiniteTransport
