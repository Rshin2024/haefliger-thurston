import AffinePlotBarMap

/-!
# Chain transport along a group embedding on a subgroup

Place the lifted tuples by a group homomorphism defined on the
specified subgroup. An arbitrary extension of the inverse on its image
recovers the original chains. Both operations commute with the boundary
where they are used.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {G H : Type} [Group G] [Group H] {n : ℕ} {K : Subgroup G}

lemma send_inverse (f : H → G) (φ : K →* H) (h : ∀ g : K, f (φ g) = g.val)
    (v : Fin (n+1) → K) :
    send f (bar (φ ∘ v)) = bar (fun i => (v i).val) := by
  have e : f ∘ orient (φ ∘ v) = orient (fun i => (v i).val) := by
    funext i
    change f (φ (v i) * (φ (v (Fin.last n)))⁻¹) = _
    rw [← map_inv,← map_mul,h]
    rfl
  rw [send_bar,e]
  exact bar_translate (fun i => (v i).val) (v (Fin.last n)).val⁻¹

lemma send_inverse_boundary (f : H → G) (φ : K →* H) (h : ∀ g : K, f (φ g) = g.val)
    (v : Fin (n+2) → K) :
    barBoundary (send f (bar (φ ∘ v))) = send f (barBoundary (bar (φ ∘ v))) := by
  rw [send_inverse f φ h,bar_boundary,bar_boundary,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg ((-1:ℤ)^i.val • ·) (send_inverse f φ h (v ∘ i.succAbove)).symm

/-- An arbitrary extension of a function from a subgroup. -/
def offGroup (φ : K →* H) (g : G) : H := by
  classical
  exact if h : g ∈ K then φ ⟨g,h⟩ else 1

lemma offGroup_on (φ : K →* H) (g : K) : offGroup φ g.val = φ g := by
  classical
  rw [offGroup,dite_eq_left g.property]

def undo (φ : K →* H) (g : H) : G := (Function.invFun φ g).val

lemma undo_on (φ : K →* H) (h : Function.Injective φ) (g : K) : undo φ (φ g) = g.val := by
  rw [undo,Function.leftInverse_invFun h g]

end HaefligerThurston.AffinePlot.Stairs
