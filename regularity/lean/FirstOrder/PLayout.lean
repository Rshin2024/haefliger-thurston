import FirstOrder.PFace

/-! A total-complex layout for an admissible horizontal differential. -/
noncomputable section
namespace HTFirst.Horizontal
open FiniteOrderTools FiniteOrderTools.Assembly FiniteOrderTools.Refinement

/-- The signed vertical boundary and the masked horizontal differential
use the same projected slot complex in every column. -/
def layout {T G V : Type} [AddCommGroup G] [AddCommGroup V]
    (D : Horizontal T) (L : Slots T G V) (H : D.Admissible L) :
    Layout (fun _ => L) where
  face := D.face L
  subtract r _ x _ y _ := by
    funext j
    by_cases h : j = r
    · subst j
      simp [face]
    · by_cases e : j + 1 = r <;> simp [face, h, e]
  grade n r hr x hx := by
    have bottom (e : r = n + 1) : L.Q.d x = 0 := by
      rw [show n + 1 - r = 0 by omega] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      change coord L.d (L.eval z) = 0
      rw [L.diff 0 z hz, L.bottom z hz, map_zero]
    have above (j : ℕ) (hj : n < j) : D.face L r x j = 0 := by
      by_cases e : j = r
      · simp [face, e, bottom (by omega)]
      · simp [face, e, show j + 1 ≠ r by omega]
    refine ⟨?_, above⟩
    intro j
    by_cases hj : n < j
    · rw [above j hj]
      exact AddSubgroup.zero_mem _
    unfold face
    apply AddSubgroup.add_mem
    · split
      · subst j
        rw [show n + 1 - r = n - r + 1 by omega] at hx
        exact sign_mem _ (L.Q.down _ x hx)
      · exact AddSubgroup.zero_mem _
    · split
      · rw [show n + 1 - r = n - j by omega] at hx
        exact H _ _ (L.masked _ hx {t | D.deg t = r})
      · exact AddSubgroup.zero_mem _
  lower r _ x _ j hj := by
    simp [face, show j ≠ r by omega, show j + 1 ≠ r by omega]
  vertical r _ x _ := by simp [face]

end HTFirst.Horizontal
