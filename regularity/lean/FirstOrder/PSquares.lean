import FirstOrder.PBoundary
import FirstOrder.PCommute

/-! The total boundary squares to zero on admissible single columns. -/
namespace HTFirst.Horizontal
open FiniteOrderTools FiniteOrderTools.Assembly FiniteOrderTools.Refinement

theorem layout_squares {T G V : Type} [AddCommGroup G] [AddCommGroup V]
    (D : Horizontal T) (L : Slots T G V) (H : D.Admissible L)
    (δ : G →+ G) (hδ : ∀ t, L.d t = δ) (p : ℕ) :
    (D.layout L H).Squares p := by
  intro r _ hr x hx
  have hf := (D.layout L H).grade (p+1) r (by omega) x hx
  funext j
  by_cases hj : j ≤ p+1
  · rw [D.boundary_apply L H _ hf.2 j hj, Pi.zero_apply]
    change D.hmap (j+1) (D.face L r x (j+1)) + sign _ j (L.Q.d (D.face L r x j)) = 0
    by_cases mid : j+1 = r
    · subst r
      unfold face
      rw [ite_eq_left rfl, ite_eq_right (show j+1+1 ≠ j+1 by omega), add_zero,
        ite_eq_right (show j ≠ j+1 by omega), ite_eq_left rfl, zero_add,
        sign_natural, D.hmap_commute L δ hδ, sign_succ, neg_add_cancel]
    have hh : D.hmap (j+1) (D.face L r x (j+1)) = 0 := by
      unfold face
      rw [ite_eq_right mid, zero_add]
      by_cases e : j+1+1 = r
      · rw [ite_eq_left e, ← e, D.hmap_sq]
      · rw [ite_eq_right e, map_zero]
    rw [hh, zero_add]
    unfold face
    rw [ite_eq_right mid, add_zero]
    by_cases e : j = r
    · have sq : L.Q.d (L.Q.d x) = 0 := by
        apply L.Q.sq (p+1-r)
        rw [show p+1-r+1 = p+2-r by omega]
        exact hx
      rw [ite_eq_left e, sign_natural, sq, map_zero, map_zero]
    · rw [ite_eq_right e, map_zero, map_zero]
  · exact ((D.layout L H).down hf).2 j (by omega)

end HTFirst.Horizontal
