import ValueEnter

/-! Recovery on normalized homology with no metric condition on
the chosen linear reference isomorphism. -/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Smooth Motion ThinArray Fourier.Vertical
open Placement.Linear (ordinary changed linearMap slots family)
open Placement.Linear.Model
open AffinePlot (Plot)
open Filter Real
open scoped Classical RealInnerProductSpace
variable {ι I F : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n p : ℕ} {a : Weight I} {X : Stage ι I}
  (e : Space ι ≃L[ℝ] ℝ × F)

variable {d : X.allowed} {w : Witness a}

open Assembly
variable {q : Charts I (Space ι) F} (P : Receipt.Prior ι I F (p+1))
  (u : X.reserved=∅) (h : Points e d)

include P in
theorem return_fixed (l : Aligned q d.val.axis) (s : Motion.Positive q e)
    (z : (slots a ℝ F).Q.cycles (p+1)) :
    (Receipt.read a l).map (p+1) ((fixed_enter e a u h).map (p+1)
      ((slots a ℝ F).Q.cls (p+1) z)) = (slots a ℝ F).Q.cls (p+1) z := by
  apply ThinArray.Internal.Comparison.directions
    (Receipt.transition (uniform_positive e I) s a) P.strip P.thin
  intro i
  change Receipt.pointwise q (write (uniform e I) z.val) i =
    (linearMap ((uniform e I).frame i |>.symm.trans (q.frame i))).linear (z.val i)
  have g := congrFun (read_write (q:=uniform e I) z.val) i
  exact (Receipt.transit e (q.frame i) (Receipt.undo _ (write (uniform e I) z.val i))).trans (congrArg _ g)

def identified (e : Space ι ≃L[ℝ] ℝ × F) (i : I)
    (z : I → (ordinary (ℝ × F)).A) :=
  _root_.HaefligerThurston.Vertical.project (FiniteSlot.model (Space ι))
    ((Receipt.embed (Space ι)).linear ((linearMap e.symm).linear (z i)))

include u in
theorem fixed_value (v : ∀ i, X.axes i = ⊤) (z : (slots a ℝ F).Q.cycles (p+1)) :
    ∃ x : (X.signedSlots a).Q.cycles (p+1),
      (∀ i, x.val i=identified e i z.val) ∧
      Receipt.signed P X a e ((X.signedSlots a).Q.cls (p+1) x) =
        (slots a ℝ F).Q.cls (p+1) z := by
  obtain ⟨d,h⟩ := exists_axis e v
  obtain ⟨q,s,l⟩ := frames d.val.axis X.index e
  let := empty u
  let z' := (fixed_enter e a u h).cyc (p+1) z
  refine ⟨(Receipt.sign X a).cyc (p+1) ((X.directionIncl a d).cyc (p+1) z'),fun _ => rfl,?_⟩
  exact (Receipt.signed_eval P l s ((X.directionSlots a d).Q.cls (p+1) z')).trans
    (return_fixed e P u h l s z)

end HaefligerThurston.Fourier.Root
