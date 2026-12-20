import Range.SReadCore
import Range.SPointBase
import Range.TJoin
import Range.CSmallAffine

/-! Marked labels obtained by affine restriction to an address tuple. -/
noncomputable section
namespace HTRange.S
open FiniteTransport FiniteOrderTools
open FiniteOrderTools.AffinePlot (corner)

variable {n r p k j B : ℕ} {M : Marks}

/-- Read the input at the affine simplex spanned by the actual vertices of this slot. -/
def readAt (B : ℕ) (V : Fin (k+1) → Addr p)
    (q : YObj n r M Set.univ p) (a : Addr p) : YObj n r M Set.univ k :=
  (affineY n r M Set.univ).read (fun i => point B (join B a (V i))) q

theorem readAt_face (B : ℕ) (V : Fin (k+1) → Addr p)
    (q : YObj n r M Set.univ p) (a : Addr p) (u : Fin (j+1) → Fin (k+1)) :
    (Y n r M Set.univ).pull (readAt B V q a) u = readAt B (V ∘ u) q a :=
  affine_read_pull (affineY n r M Set.univ) (fun i => point B (join B a (V i))) q u

theorem readAt_arrow (s t : Shape p B) (f : Arrow s t)
    (q : YObj n r M Set.univ p) (a : Addr p) :
    (Y n r M Set.univ).pull (readAt B s.V q a) f.pos = readAt B t.V q (f.map a) := by
  rw [readAt_face]
  have he : (fun i => point B (join B a ((s.V ∘ f.pos) i))) =
      (fun i => point B (join B (f.map a) (t.V i))) := by
    funext i
    rw [Function.comp_apply, f.eqn, Arrow.map, join_assoc]
  unfold readAt
  rw [he]

/-- On a side having zero weight at c, the whole label factors through the
pull along any vertex map fixing the other corners. -/
theorem readAt_side (B : ℕ) (V : Fin (k+1) → Addr p) (a : Addr p) (c : Fin (p+1))
    (hm : ∀ i, (point B (join B a (V i))).val c = 0)
    (u : Fin (p+1) → Fin (p+1)) (hu : ∀ i, i ≠ c → u i = i)
    {q₁ q₂ : YObj n r M Set.univ p}
    (he : (Y n r M Set.univ).pull q₁ u = (Y n r M Set.univ).pull q₂ u) :
    readAt B V q₁ a = readAt B V q₂ a :=
  affine_read_side (affineY n r M Set.univ) (fun i => point B (join B a (V i)))
    c hm u hu (q₁ := q₁) (q₂ := q₂) he

/-- An ordered list of actual corners reads by ordinary vertex pullback. -/
theorem readAt_corner (B : ℕ) (V : Fin (k+1) → Addr p)
    (q : YObj n r M Set.univ p) (a : Addr p) (u : Fin (k+1) → Fin (p+1))
    (hv : ∀ i, point B (join B a (V i)) = corner (u i)) :
    readAt B V q a = (Y n r M Set.univ).pull q u := by
  have he : (fun i => point B (join B a (V i))) = corner ∘ u := funext hv
  unfold readAt
  rw [he]
  exact (affineY n r M Set.univ).vertex u q

end HTRange.S
