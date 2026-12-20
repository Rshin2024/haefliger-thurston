import FiniteDirect.GermCollapse
import FiniteDirect.GermSphereQuotient

/-! Actual extension of a prescribed boundary map.
The map is fixed on its whole domain, not just up to homotopy. -/
noncomputable section
namespace FiniteOrderTools.Extension
open scoped Topology unitInterval
open Hur
variable {k n : ℕ} {X : Type} [TopologicalSpace X] {x y : X}

lemma simplex_extension (hk : 0 < k) (h₀ : Subsingleton (π_ 0 X x))
    (hₖ : Subsingleton (π_ k X x)) (f : C(SphereGlue.Edge k,X)) :
    ∃ g : C(S (k+1),X), ∀ t : SphereGlue.Edge k, g t.val = f t := by
  have h := collapse_null hk h₀ hₖ (SphereGlue.project k)
    (project_surjective hk) (project_time_quotient hk)
    (fun e => project_fibers e)
    (fun s t a b => (project_fibers_iff s t).mpr (.inr ⟨a,b⟩)) f
  obtain ⟨H⟩ := h.symm
  exact Closed.Extension.exists_extension (x:=x) f H.toContinuousMap H.apply_zero H.apply_one

end FiniteOrderTools.Extension
