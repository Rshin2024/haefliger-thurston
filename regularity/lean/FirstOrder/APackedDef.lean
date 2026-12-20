import FirstOrder.APlace

/-! # Pointwise specification for an array after placement -/
noncomputable section
namespace HTFirst.A
open FiniteTransport

variable {n k : ℕ} {I T : Type}

/-- A packed array is specified by its transport on each occupied ball
and the identity everywhere else. -/
structure Packs (L : Place n I T) (x : Arr n (I × T) k) (y : Arr n I k) : Prop where
  onBall : ∀ i t, L.active i t → ∀ (a b : Δ k) (v : E n), v ∈ L.ball i t →
    (y.val i).val a b v = L.chart i t ((x.val (i,t)).val (rho a) (rho b) ((L.chart i t).symm v))
  off : ∀ i (a b : Δ k) (v : E n), (∀ t, L.active i t → v ∉ L.ball i t) →
    (y.val i).val a b v = v

/-- Always defined for linear extension. Only the branch on fitted inputs
is used to commute with faces. -/
def packed (L : Place n I T) (x : Arr n (I × T) k) : Arr n I k := by
  classical
  exact if h : ∃ y, Packs L x y then h.choose else base n I k

theorem packed_spec {L : Place n I T} {x : Arr n (I × T) k} (h : ∃ y, Packs L x y) :
    Packs L x (packed L x) := by
  classical
  rw [packed, dite_eq_left h]
  exact h.choose_spec

theorem Packs.unique {L : Place n I T} {x : Arr n (I × T) k} {y z : Arr n I k}
    (hy : Packs L x y) (hz : Packs L x z) : y = z := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext a b v
  by_cases h : ∃ t, L.active i t ∧ v ∈ L.ball i t
  · obtain ⟨t, ht, hv⟩ := h
    exact (hy.onBall i t ht a b v hv).trans (hz.onBall i t ht a b v hv).symm
  · have hout : ∀ t, L.active i t → v ∉ L.ball i t := fun t ht hv => h ⟨t,ht,hv⟩
    exact (hy.off i a b v hout).trans (hz.off i a b v hout).symm

theorem packed_base (L : Place n I T) (k : ℕ) :
    packed L (base n (I × T) k) = base n I k := by
  have h : Packs L (base n (I × T) k) (base n I k) := by
    constructor
    · intro i t _ a b v _
      exact ((L.chart i t).apply_symm_apply v).symm
    · intro i a b v _
      rfl
  exact (packed_spec ⟨_,h⟩).unique h

end HTFirst.A
