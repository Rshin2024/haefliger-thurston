import Range.QTransfer

/-!
# Integral plot homology gives reduced chain fillings

This is the reverse direction of HTRange.plot_consequence. An unmarked
plot already has a common compact support, so forgetting the support
witness and then restoring it is the identity on supported plots.
-/

noncomputable section
namespace HTEndpoint

open HTRange Critical.Component FiniteTransport CategoryTheory.Limits
open FiniteOrderTools

private def forget (n r : ℕ) :
    Strip.Map (strip (X n r Set.univ)) (plots n r) where
  app z := z.val
  natural _ _ := rfl

private def restore (n r : ℕ) :
    Strip.Map (plots n r) (strip (X n r Set.univ)) where
  app z := ⟨z, by
    obtain ⟨R,hR⟩ := (show Plot (E n) r _ from z).regular.support
    exact ⟨_,isCompact_closedBall 0 R,Set.subset_univ _,hR⟩⟩
  natural _ _ := rfl

theorem fill_of_homology (n r p : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ p →
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) k)) :
    ∀ j : ℕ, j ≤ p → Fill (X n r Set.univ) j := by
  have a : Strip.Acyclic (plots n r) p := ((plots n r).acyclic_iff p).mpr h
  have b : Strip.Acyclic (strip (X n r Set.univ)) p :=
    a.retract (forget n r) (restore n r) (fun _ _ => rfl)
  intro j hj
  rcases Nat.eq_zero_or_pos j with h₀|h₁
  · rw [h₀]
    exact fill_zero _
  · exact fill_of_strip b j h₁ hj

end HTEndpoint
