import FiniteDirect.Order
import FiniteDirect.BoxObject

/-! Spatial cubes and compact rectangles. -/
noncomputable section
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open Set

def brick (l u : Fin n → ℝ) : Set (E n) := {x | ∀ j, l j ≤ x j ∧ x j ≤ u j}

theorem brick_compact (l u : Fin n → ℝ) : IsCompact (brick l u) := by
  let V (j : Fin n) := Icc (l j) (u j)
  have c : IsCompact (univ.pi V) := isCompact_univ_pi fun _ => isCompact_Icc
  have h : brick l u = WithLp.toLp 2 '' (univ.pi V) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x,fun j _ => hx j,rfl⟩
    · rintro ⟨z,hz,rfl⟩ j
      exact hz j (mem_univ j)
  exact h.symm ▸ c.image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

lemma unit_compact (n : ℕ) : IsCompact (unitRegion n).K :=
  brick_compact (n:=n) (fun _ => -1) (fun _ => 1)

lemma unit_origin (n : ℕ) : (0 : E n) ∈ (unitRegion n).K :=
  fun _ => ⟨neg_nonpos.mpr zero_le_one,zero_le_one⟩

end FiniteTransport.Box
