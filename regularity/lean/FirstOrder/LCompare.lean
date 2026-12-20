import FirstOrder.LAligned
import FirstOrder.LBridge
import FirstOrder.AChain

/-!
# Matched placements of fitted cycles are homologous

An index can have any finite number of copies. The comparison only
uses chart agreement where the original input can move points.
-/
noncomputable section
namespace HTFirst.Local
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n k p : ℕ} {I J T T' : Type} {B : Actor n I}
    {L : A.Place n I T} {L' : A.Place n I T'}
    {h : I × T → Option J} {h' : I × T' → Option J}
    {Q : J → ℝ}

theorem Match.packed (M : Match B L L' h h' Q)
    (hf : ∀ u, (h ⁻¹' {some u}).Finite) (hf' : ∀ u, (h' ⁻¹' {some u}).Finite)
    (x : Arr n J k) (hx : ∀ u, A.Fit (Q u) (x.val u)) :
    Local.act B (A.packed L ((copySome n h hf).f x)) =
      A.packed L' ((copySome n h' hf').f x) :=
  M.act hx
    (reads_of_pack hf M.size hx (A.packed_fitted L _ (fit_copy L h hf M.size x hx)))
    (reads_of_pack hf' M.size' hx (A.packed_fitted L' _ (fit_copy L' h' hf' M.size' x hx)))

lemma packed_copy_gen (L : A.Place n I T) (h : I × T → Option J)
    (hf : ∀ u, (h ⁻¹' {some u}).Finite) (x : Arr n J k) :
    A.pack L ((copySome n h hf).linear (Model.gen (M := X n J) (n:=k) x)) =
      Model.gen (M:=X n I) (n:=k) (A.packed L ((copySome n h hf).f x)) :=
  (congrArg (A.pack L) ((copySome n h hf).linear_gen x)).trans
    (A.pack_gen L ((copySome n h hf).f x))

theorem Match.linear (M : Match B L L' h h' Q)
    (hf : ∀ u, (h ⁻¹' {some u}).Finite) (hf' : ∀ u, (h' ⁻¹' {some u}).Finite)
    {z : (X n J).A} (hz : z ∈ A.Fits (n:=n) Q) :
    (action B).linear (A.pack L ((copySome n h hf).linear z)) =
      A.pack L' ((copySome n h' hf').linear z) := by
  refine A.fits_eq
    (f := (action B).linear.comp ((A.pack L).comp (copySome n h hf).linear))
    (g := (A.pack L').comp (copySome n h' hf').linear) hz ?_
  intro k x hx
  exact (congrArg (action B).linear (packed_copy_gen L h hf x)).trans
    ((action_gen B _).trans ((congrArg (fun y : Arr n I k => Model.gen (M:=X n I) (n:=k) y)
      (M.packed hf hf' x hx)).trans (packed_copy_gen L' h' hf' x).symm))

theorem Match.compare (M : Match B L L' h h' Q)
    (hf : ∀ u, (h ⁻¹' {some u}).Finite) (hf' : ∀ u, (h' ⁻¹' {some u}).Finite)
    (z : (X n J).complex.cycles p) (hz : z.val ∈ A.Fits (n:=n) Q) :
    A.pack L' ((copySome n h' hf').linear z.val) - A.pack L ((copySome n h hf).linear z.val) ∈
      (X n I).complex.bounds p := by
  have hp : (copySome n h hf).linear z.val ∈ (X n (I × T)).complex.cycles p :=
    ((copySome n h hf).chain.cyc p z).property
  have hpack := A.pack_cycle L hp (fits_copy L h hf M.size hz)
  rw [← M.linear hf hf' hz]
  exact act_homol B ⟨_,hpack⟩

#print axioms Match.compare
end HTFirst.Local
