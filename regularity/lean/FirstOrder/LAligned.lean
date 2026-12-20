import FirstOrder.LRead

/-!
# Conjugating a matched pair of placements

The affine rule is tested before and after a single transport. Its
post-transport use is legitimate because the transport preserves the
original support ball. The reverse matching condition handles points
where only the target is initially known to move.
-/
noncomputable section
namespace HTFirst.Local
open FiniteTransport

variable {n k : ℕ} {I J T T' : Type} {B : Actor n I}
    {L : A.Place n I T} {L' : A.Place n I T'}
    {h : I × T → Option J} {h' : I × T' → Option J}
    {Q : J → ℝ} {x : Arr n J k} {v v' : Arr n I k}

theorem Match.equivariant (M : Match B L L' h h' Q)
    (hx : ∀ u, A.Fit (Q u) (x.val u))
    (r : Reads L h Q x v) (r' : Reads L' h' Q x v')
    (i : I) (a b : Δ k) (y : E n) :
    B.toPerm i ((v.val i).val a b y) = (v'.val i).val a b (B.toPerm i y) := by
  have via (t : T) (t' : T') (u : J)
      (ht : L.active i t) (hu : h (i,t) = some u)
      (ht' : L'.active i t') (hu' : h' (i,t') = some u)
      (he : ∀ z, ‖z‖ ≤ Q u → B.toPerm i (L.chart i t z) = L'.chart i t' z)
      (z : E n) (hz : ‖z‖ ≤ Q u) (hy : y = L.chart i t z) :
      B.toPerm i ((v.val i).val a b y) = (v'.val i).val a b (B.toPerm i y) := by
    rw [hy,r.chart i t u ht hu a b z hz,
      he _ (stays (hx u) a b z hz),he z hz,r'.chart i t' u ht' hu' a b z hz]
  by_cases h₀ : (v.val i).val a b y = y
  · by_cases h₁ : (v'.val i).val a b (B.toPerm i y) = B.toPerm i y
    · rw [h₀,h₁]
    obtain ⟨t',u,ht',hu',z,hz,hy⟩ := r'.moved i a b _ h₁
    obtain ⟨t,ht,hu,he⟩ := M.backward i t' u ht' hu'
    exact via t t' u ht hu ht' hu' he z hz
      ((B.toPerm i).injective (hy.trans (he z hz).symm))
  obtain ⟨t,u,ht,hu,z,hz,hy⟩ := r.moved i a b y h₀
  obtain ⟨t',ht',hu',he⟩ := M.forward i t u ht hu
  exact via t t' u ht hu ht' hu' he z hz hy

theorem Match.act (M : Match B L L' h h' Q)
    (hx : ∀ u, A.Fit (Q u) (x.val u))
    (r : Reads L h Q x v) (r' : Reads L' h' Q x v') :
    Local.act B v = v' := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext a b y
  rw [act_apply,M.equivariant hx r r',Equiv.apply_symm_apply]

end HTFirst.Local
