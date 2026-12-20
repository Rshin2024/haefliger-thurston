import Range.QTransfer

/-! # Extending a prescribed sphere in the strict range -/
noncomputable section
namespace HTRange
open FiniteOrderTools

theorem strict_div {n r : ℕ} (hn : 0 < n) :
    (n-1)/(r-1)*(r-1) < n :=
  (Nat.div_mul_le_self (n-1) (r-1)).trans_lt (by omega)

theorem extensions_of_geo (geo : ProjectionStep) (n r p : ℕ) (hr : 2 ≤ r) (hn : p*(r-1) < n)
    (i : ℕ) (hi : i ≤ n+p) (f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)) :
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  let x := PlainFiniteHaefliger.basepoint n
  let e := PlainFiniteHaefliger.fiberHomeo n
  have a : Direct.UpTo (FiniteGerms.Framed n) (n+p) :=
    fun j hj => FiniteDirect.Recovery.null_of_plain_pi (by omega) x
      (connectivity_of_geo geo n r p hr hn x j hj)
  obtain ⟨g,hg⟩ := a.fills hi ((⟨e,e.continuous⟩ :
    C(PlainFiniteHaefliger.Framed n,FiniteGerms.Framed n)).comp f)
  refine ⟨(⟨e.symm,e.symm.continuous⟩ :
        C(FiniteGerms.Framed n,PlainFiniteHaefliger.Framed n)).comp g, fun z => ?_⟩
  exact (congrArg e.symm (hg z)).trans (e.symm_apply_apply (f z))

end HTRange
