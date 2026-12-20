import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.UnitInterval

/-!
# Two ways across a square

A square with constant top and with boundary paths p, q, r on the
bottom, left and right respectively gives p followed by r homotopic to q.
An idempotent loop is null as a path with fixed endpoints.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology unitInterval
open Set

private def low : Path ((0:I),(0:I)) (1,1) :=
  (show Path ((0:I),(0:I)) (1,0) from
    ⟨⟨fun t => (t,0),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩).trans
      ⟨⟨fun t => (1,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩

private def high : Path ((0:I),(0:I)) (1,1) :=
  (show Path ((0:I),(0:I)) (0,1) from
    ⟨⟨fun t => (0,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩).trans
      ⟨⟨fun t => (t,1),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩

private def diagonal (p : I × I) : I × I :=
  (Icc.convexComb (low p.2).1 (high p.2).1 p.1,
   Icc.convexComb (low p.2).2 (high p.2).2 p.1)

private lemma diagonal_cont : Continuous diagonal := by
  have l := low.continuous.comp (continuous_snd (X := I))
  have h := high.continuous.comp (continuous_snd (X := I))
  exact (Icc.continuous_convexComb_prod.comp (l.fst.prodMk
    (h.fst.prodMk continuous_fst))).prodMk (Icc.continuous_convexComb_prod.comp
      (l.snd.prodMk (h.snd.prodMk continuous_fst)))

variable {Z : Type} [TopologicalSpace Z] {z w : Z}

theorem square (p q : Path z w) (r : Path w w)
    (F : I × I → Z) (c : Continuous F)
    (hp : ∀ t, F (t,0) = p t) (hq : ∀ t, F (0,t) = q t)
    (hr : ∀ t, F (1,t) = r t) (hw : ∀ t, F (t,1) = w) :
    (p.trans r).Homotopic q := by
  have a (t) : F (low t) = (p.trans r) t := by
    rw [low,Path.trans_apply,Path.trans_apply]
    split
    · exact hp _
    exact hr _
  have b (t) : F (high t) = (q.trans (Path.refl w)) t := by
    rw [high,Path.trans_apply,Path.trans_apply]
    split
    · exact hq _
    exact hw _
  refine Path.Homotopic.trans ?_ (Path.Homotopic.trans_refl q)
  refine ⟨{
    toFun := fun t => F (diagonal t)
    continuous_toFun := c.comp diagonal_cont
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    simpa only [diagonal,Icc.convexComb_zero,Prod.mk.eta] using!
      (a t : F (low t) = (p.trans r) t)
  · intro t
    simpa only [diagonal,Icc.convexComb_one,Prod.mk.eta] using!
      (b t : F (high t) = (q.trans (Path.refl w)) t)
  · intro s t ht
    change F (diagonal (s,t)) = (p.trans r) t
    rw [← a]
    rcases ht with (rfl|ht)
    · simp only [diagonal,low.source,high.source,Icc.convexComb_eq]
    change t = 1 at ht
    rw [ht]
    simp only [diagonal,low.target,high.target,Icc.convexComb_eq]

lemma idempotent (p : Path z z) (h : (p.trans p).Homotopic p) :
    p.Homotopic (Path.refl z) := by
  have a := (Path.Homotopic.refl p.symm).hcomp h
  have b := Path.Homotopic.trans_assoc p.symm p p
  have c := (Path.Homotopic.symm_trans p).hcomp (Path.Homotopic.refl p)
  exact (Path.Homotopic.refl_trans p).symm.trans
    (c.symm.trans (b.trans (a.trans (Path.Homotopic.symm_trans p))))

end FiniteOrderTools.FiniteGerms.LiftFrame
