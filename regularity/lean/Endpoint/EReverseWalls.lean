import Range.CGeom
import Disproof.GReverse
import Disproof.GWindow

/-!
# Recovering joint transports in arbitrary degrees from the unmarked cube

Induct first on the requested range of joint homology. The preceding
joint range supplies lower fillings for every rectangle. Induction on
the marked coordinates then applies the reverse cut at the next degree.
-/
noncomputable section
namespace HTEndpoint

open FiniteOrderTools Strip
open FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity]

/-- Restore all walls in a single degree, using the lower joint range
to supply both-end fillings for each slab. -/
private theorem recover_walls {n q : ℕ}
    (low : Acyclic (transports n) q)
    (h : Acyclic (obj (unitRegion n)) (n+q+1)) :
    Acyclic (obj (walls (fun _ : Fin n => -1) (fun _ => 1) Finset.univ)) (q+1) := by
  let l : Fin n → ℝ := fun _ => -1
  let u : Fin n → ℝ := fun _ => 1
  have hu : ∀ i, l i < u i := fun _ => neg_lt_self zero_lt_one
  have empty : walls l u ∅ = unitRegion n := by
    refine region_eq rfl ?_
    ext x
    simp [walls, unitRegion]
  rw [← empty, Nat.add_comm n q] at h
  have mark (A : Finset (Fin n)) (j : ℕ) (hc : A.card + j = n) :
      Acyclic (obj (walls l u A)) (q+j+1) := by
    induction A using Finset.induction_on generalizing j with
    | empty =>
      have hj : j = n := by simpa using hc
      subst j
      exact h
    | @insert r A hr ih =>
      let D : Slab n := ⟨l, u, hu, r, A, hr⟩
      have lower : D.BothEnds (q+j) := by
        intro a b hab
        rw [D.closed]
        exact HTRange.CGeom.walls low j _ hc _ _ (D.updated_lt a b hab)
      have count : A.card + (j+1) = n := by
        rw [Finset.card_insert_of_notMem hr] at hc
        omega
      have hf := ih (j+1) count
      change Acyclic (obj (walls D.l D.u D.walls)) (q+j+2) at hf
      rw [← D.same] at hf
      have hm := HTNegative.Reverse.reverse_step D (D.lt D.r) lower hf
      rw [D.closed] at hm
      simpa using hm
  exact mark Finset.univ 0 (by simp)

/-- Free-cube fillings through n+p recover joint transport fillings through p. -/
theorem joint_of_free (n p : ℕ)
    (h : Strip.Acyclic (FiniteTransport.Box.obj (FiniteTransport.Box.unitRegion n)) (n+p)) :
    Strip.Acyclic (FiniteTransport.Box.transports n) p := by
  induction p with
  | zero =>
    intro j hj
    omega
  | succ q ih =>
    have low := ih (h.mono (by omega))
    have full := recover_walls low h
    exact HTNegative.Reverse.transports_acyclic
      (wallWindow _ _ (fun _ => neg_lt_self zero_lt_one)) full

/-- No dimensional inequality or order bound is required for this equivalence. -/
theorem joint_iff_free (n p : ℕ) :
    Strip.Acyclic (transports n) p ↔ Strip.Acyclic (obj (unitRegion n)) (n+p) :=
  ⟨HTRange.CGeom.cube, joint_of_free n p⟩

end HTEndpoint
