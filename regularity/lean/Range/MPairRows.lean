import Range.MVariantData
import Range.MErase

/-! A common exterior class determines each variant once its base is fixed. -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {n r k : ℕ} {M : Marks} {U : Set (E n)}

theorem YObj.Same.eq_of_base_eq {x y : YObj n r M U k}
    (hs : x.Same y) (hb : x.base = y.base) : x = y := by
  apply YObj.ext hb
  intro i l
  apply XObj.ext
  intro t
  apply Equiv.ext
  intro a
  rw [← x.w_apply i l t a, ← y.w_apply i l t a, hs.1 i l t, hb]

/-- Erasure of the old block in the first variant determines it in the second. -/
theorem pair_row_old (x y : NObj n r M U 2 k) (i : M.B)
    (h0 : y.row 0 = (x.row 0).erased i) (hb : (y.row 1).base = (x.row 1).base) :
    y.row 1 = (x.row 1).erased i := by
  have h := y.same 1 0
  rw [h0] at h
  exact (h.trans ((x.same 0 1).erased i)).eq_of_base_eq hb

/-- When the extra base is reset, the two variants coincide. -/
theorem pair_row_new (x : NObj n r M U 2 k)
    (hb : (x.row 1).base = (x.row 0).base) : x.row 1 = x.row 0 :=
  (x.same 1 0).eq_of_base_eq hb

end HTRange
