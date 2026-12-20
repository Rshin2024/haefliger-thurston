import FirstOrder.Model
import TransportCore.PlaceComplexExact
import FiniteDirect.BoxCompact

/-! Reduced array homology and ordinary integral transport chains. -/
noncomputable section
namespace HTFirst
open FiniteOrderTools FiniteOrderTools.Placement.Linear

/-- Every zero-dimensional array is the base vertex. -/
theorem h_zero (n : ℕ) (I : Type) : Subsingleton ((X n I).complex.H 0) := by
  apply ((X n I).complex.vanishes 0).mpr
  intro z hz
  have h : z ∈ (X n I).grade 0 := hz.1
  rw [Model.grade_zero, AddSubgroup.mem_bot] at h
  subst z
  exact AddSubgroup.zero_mem _

/-- Extracting the homogeneous degree of a reduced cycle gives an ordinary cycle. -/
theorem extract_cycle {n p : ℕ} {I : Type} (z : (X n I).A)
    (h : z ∈ (X n I).grade (p+1)) (hz : (X n I).d z = 0) :
    (obj n I).d p ((X n I).extract (p+1) z) = 0 := by
  change (X n I).bd p ((X n I).extract (p+1) z) = 0
  apply (X n I).insert_injective p
  rw [Model.insert_bd, Model.insert_extract ((X n I).grade_le _ h), hz, map_zero]

private def singletonIn (n : ℕ) :
    Strip.Map (FiniteTransport.Box.transports n) (obj n Unit) where
  app t := ⟨fun _ => t, fun _ _ => Filter.eventually_cofinite.mpr (Set.toFinite _)⟩
  natural _ _ := rfl

private def singletonOut (n : ℕ) :
    Strip.Map (obj n Unit) (FiniteTransport.Box.transports n) where
  app t := t.val ()
  natural _ _ := rfl

/-- On a single index the decay requirement is vacuous. Reduced exactness
therefore gives ordinary finite integral fillings in every positive degree. -/
theorem joint_of_singleton (n : ℕ)
    (h : ∀ p : ℕ, 0 < p → Subsingleton ((X n Unit).complex.H p)) (N : ℕ) :
    Strip.Acyclic (FiniteTransport.Box.transports n) N := by
  have ha : Strip.Acyclic (obj n Unit) N := by
    intro p _
    exact (Model.exact_iff (X n Unit) p).mpr (h (p+1) (Nat.succ_pos p))
  exact ha.retract (singletonIn n) (singletonOut n) (fun _ _ => rfl)

end HTFirst
