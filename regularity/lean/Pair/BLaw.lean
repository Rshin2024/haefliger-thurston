import Pair.BWeight

/-! The terminal covector is fixed across row changes. The common
column factor therefore leaves an untwisted scalar cocycle. -/
noncomputable section
namespace HTPair.B.GoodAt

variable {d : Shape} {G : Type} [Group G] {P : Dynamics d G}
  {F : Fin d.p → G} {flatG : G → Prop} {D : Coeffs P F flatG}
  {y : P.Y} {q : Freq d} (h : GoodAt D y q)

include h

theorem raw_tied (j : G × Fin d.p) {u v : G} (he : P.tie y u v) (b : G) :
    raw D j u y q b = raw D j v y q b := by
  have ht : P.tie (P.T u y) (b * u⁻¹) (b * v⁻¹) := by
    apply (P.tie_shift y u _ _).mpr
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      (P.tie_left y (b * v⁻¹) v u).mpr ((P.tie_equiv y).symm he)
  rw [raw_eq, raw_eq]
  by_cases hb : P.cov b y q.val ∈ window d
  · rw [dite_eq_left hb, dite_eq_left hb, ← P.tie_T he,
      (h.test u b hb).tied j.1 j.2 _ _ ht]
  · rw [dite_eq_right hb, dite_eq_right hb]

theorem raw_add (g k : G) (i : Fin d.p) (u b : G) :
    raw D (g*k,i) u y q b = raw D (k,i) u y q b + raw D (g,i) (k*u) y q b := by
  rw [raw_eq, raw_eq, raw_eq]
  by_cases hb : P.cov b y q.val ∈ window d
  · simp only [dite_eq_left hb, (h.test u b hb).law g k i,
      P.T_mul k u y, mul_inv_rev k u, mul_assoc b, mul_add]
  · simp only [dite_eq_right hb, add_zero]

theorem raw_zero (g : G) (hg : flatG g) (i : Fin d.p) (u b : G) :
    raw D (g,i) u y q b = 0 := by
  rw [raw_eq]
  by_cases hb : P.cov b y q.val ∈ window d
  · simp only [dite_eq_left hb, (h.test u b hb).zero g hg i, mul_zero]
  · rw [dite_eq_right hb]

end HTPair.B.GoodAt
