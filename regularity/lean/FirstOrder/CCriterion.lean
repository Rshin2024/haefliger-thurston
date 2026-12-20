import FirstOrder.CCancel
import FirstOrder.CReserve
import FirstOrder.RInterface
import FirstOrder.MDiagonal
import FirstOrder.AChain
import FirstOrder.ACycle
import FirstOrder.CCompareData

/-! # Evaluation of the finite relation in the original array complex -/

noncomputable section
namespace HTFirst

/-- The diagonal primitives and the primitive of the relation are chosen
before the placement. One comparison for each endpoint pair then cancels
the packed differences, leaving the packed root as a boundary. -/
theorem Relation.evaluate_of_comparison {n p : ℕ} [NeZero n] {I : Type} [Countable I]
    {z : (X n I).complex.cycles p} (R : Relation n p I z)
    (low : Lower n p) (hp : 0 < p) (compare : S.Comparison n p I R.T) :
    z.val ∈ (X n I).complex.bounds p := by
  obtain ⟨U, hU, dU⟩ := R.fill
  have split (c : Fin R.k) := twin_diagonal low hp (R.u c).val (R.u c).property
  choose W hW dW using fun c => ((X n (I × (R.D c × Bool))).complex.boundary p).mp (split c)
  choose Q hQ hx hw using fun c => C.pair_cost (R.u c).val (W c)
  obtain ⟨P, hP, hz, hf, hs, ht⟩ := C.joint_cost R.s R.t R.o z.val U Q
  obtain ⟨L, hL, ha, he⟩ := compare P hP
  subst P
  apply A.root_reflect L R.o (fun i => ha i R.o) z hz
  refine C.cancel (p := p) (A.pack L) _ U
    (fun c => (put n I (R.s c)).linear (R.u c).val)
    (fun c => (put n I (R.t c)).linear (R.u c).val)
    dU (A.pack_grade L hU) (A.pack_d L hf) ?_
  intro c
  exact he (R.s c) (R.t c) (Q c) (hQ c) (hs c) (ht c)
    (R.u c).val (R.u c).property (hx c) (W c) (hW c) (hw c) (dW c)

end HTFirst
