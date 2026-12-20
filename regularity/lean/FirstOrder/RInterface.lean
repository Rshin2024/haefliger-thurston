import FirstOrder.MIndex

/-! The finite relation between an initial array and finitely many pairs of
reindexed cycles. The support bounds for its placement can be chosen after
the primitive witnessing the final field has been selected. -/
noncomputable section
namespace HTFirst

structure Relation (n p : ℕ) (I : Type) (z : (X n I).complex.cycles p) where
  T : Type
  [count : Countable T]
  o : T
  k : ℕ
  D : Fin k → Type
  [countD : ∀ c, Countable (D c)]
  s : ∀ c, D c ↪ T
  t : ∀ c, D c ↪ T
  u : ∀ c, (X n (I × D c)).complex.cycles p
  fill : (root n I o).linear z.val -
    ∑ c, ((put n I (t c)).linear (u c).val - (put n I (s c)).linear (u c).val)
    ∈ (X n (I × T)).complex.bounds p

attribute [instance] Relation.count Relation.countD

end HTFirst
