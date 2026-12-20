import FiniteDirect.DirectSpheres
import FiniteDirect.RecoveryExtractNull

/-!
# Prescribed round-sphere extensions at finite order

The degree bound is arbitrary. The free nullhomotopy lemma also handles
degree zero, so the extension then has both prescribed endpoint values.
-/

noncomputable section
namespace HTEndpoint
open FiniteOrderTools
open scoped Topology

theorem round_of_through (n r N : ℕ) (hn : 0 < n)
    (h : ∀ x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n, ∀ i : ℕ, i ≤ N →
      Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x))
    (i : ℕ) (hi : i ≤ N)
    (f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)) :
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  let x := PlainFiniteHaefliger.basepoint n
  let e := PlainFiniteHaefliger.fiberHomeo n
  have a : Direct.UpTo (FiniteGerms.Framed n) N :=
    fun j hj => FiniteDirect.Recovery.null_of_plain_pi hn x (h x j hj)
  obtain ⟨g,hg⟩ := a.fills hi ((⟨e,e.continuous⟩ :
    C(PlainFiniteHaefliger.Framed n,FiniteGerms.Framed n)).comp f)
  refine ⟨(⟨e.symm,e.symm.continuous⟩ :
    C(FiniteGerms.Framed n,PlainFiniteHaefliger.Framed n)).comp g, fun z => ?_⟩
  exact (congrArg e.symm (hg z)).trans (e.symm_apply_apply (f z))

theorem round_of_question (n r : ℕ) (hn : 0 < n)
    (h : @PlainFiniteHaefliger.QuestionAt ⟨r-1⟩ n)
    (i : ℕ) (hi : i ≤ n+1)
    (f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n)) :
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
      @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z :=
  round_of_through n r (n+1) hn h i hi f

end HTEndpoint
