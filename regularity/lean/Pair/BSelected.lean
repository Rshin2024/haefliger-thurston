import Pair.BRows
import Pair.BLaw
import Pair.BHit
import Pair.VFiber

/-! # The scalar laws preserved by the same averaged column in both colors -/
noncomputable section
namespace HTPair.B

variable {G : Type} [Group G] {d : Shape} {P : Dynamics d G} {F : Fin d.p → G}
    {flatG : G → Prop} {D : Coeffs P F flatG}

lemma GoodAt.raw_eq (j : G × Fin d.p) (u : G) {y : P.Y} {q : Freq d}
    (h : GoodAt D y q) (b : G) :
    P.fiber.raw D.K j u y q b = raw D j u y q b :=
  congrArg (P.weight u y q * ·) (h.rows j u (b * u⁻¹))

theorem raw_of_selected
    {C : Set (P.Y × Freq d)} {y : P.Y} {W : G × Fin d.p → G → ℝ}
    (hC : ∀ q, (y,q) ∈ C → GoodAt D y q)
    {c : ℝ} (hc : 0 < c) (hy : c ≤ P.b y)
    (h : V.Selected P.fiber D.K C y W) (q₀ : Freq d) :
    RawTest P.space (P.point (y,q₀)) F flatG W := by
  constructor
  · exact h.bound
  · intro j u v he
    refine h.eq j u j v fun q hq b => ?_
    have e := hC q hq
    rw [e.raw_eq, e.raw_eq]
    exact e.raw_tied j he b
  · intro g k i u
    refine h.add (g*k,i) u (k,i) u (g,i) (k*u) fun q hq b => ?_
    have e := hC q hq
    rw [e.raw_eq, e.raw_eq, e.raw_eq]
    exact e.raw_add g k i u b

  · intro g hg i u
    refine h.zero (g,i) u fun q hq b => ?_
    have e := hC q hq
    rw [e.raw_eq]
    exact e.raw_zero g hg i u b
  · intro i j he u
    refine h.zero (F i,j) u fun q hq b => ?_
    have e := hC q hq
    rw [e.raw_eq]
    exact e.raw_miss i j he u b
  · intro u
    refine h.eq (F 0,0) u (F 1,1) u fun q hq b => ?_
    have e := hC q hq
    rw [e.raw_eq, e.raw_eq]
    exact e.raw_equal u b
  · refine (half_pos hc).trans_le (h.hit (F 0,0) c hc ?_ ?_)
    · intro q hq b hb
      have e := hC q hq
      rw [e.raw_eq]
      exact e.raw_anchor hc hy b hb
    · intro q hq b hb
      have e := hC q hq
      rw [e.raw_eq]
      exact e.raw_off b hb

end HTPair.B

