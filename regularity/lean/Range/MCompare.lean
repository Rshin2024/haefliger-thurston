import Range.MCechLift
import Range.MPair
import Range.MClock

/-!
# Descending the number of marks

After correcting a lift to preserve activity, a cycle in the kernel
of the exterior quotient is the difference of two variants. This costs
one additional block, of length one, at the current degree.
-/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear

variable {n r p : ℕ}

def ActiveFill (n r p : ℕ) (M : Marks) : Prop :=
  ∀ z ∈ (Y n r M Set.univ).complex.cycles p, Active z →
    z ∈ (Y n r M Set.univ).complex.bounds p

theorem active_quotient_kernel (low : Lower n r p) {M : Marks}
    (larger : ActiveFill n r p (M.plus 1))
    (z : (Y n r M Set.univ).A) (hz : z ∈ (Y n r M Set.univ).complex.cycles p)
    (ha : Active z) (hq : (q n r M Set.univ).linear z = 0) :
    z ∈ (Y n r M Set.univ).complex.bounds p := by
  obtain ⟨v,hv,he⟩ := lift_pair_cycle low z hz hq
  obtain ⟨x,hx,hxa,hxe⟩ := pair_active hv (by rw [he]; exact ha)
  have hb := pair_to_bound (v := (assemble n r M Set.univ 1).linear x)
    ((assemble n r M Set.univ 1).chain.onBounds p (larger x hx hxa))
  rwa [hxe,he] at hb


theorem active_of_quotient (low : Lower n r p) {M : Marks}
    (kill : Kill n r p M) (larger : ActiveFill n r p (M.plus 1)) :
    ActiveFill n r p M := by
  intro z hz ha
  obtain ⟨w,hw,hwa,hq⟩ := adjust_active ha (kill z hz)
  have hc : z - w ∈ (Y n r M Set.univ).complex.cycles p :=
    AddSubgroup.sub_mem _ hz ((Y n r M Set.univ).complex.bounds_le p hw)
  have hb := active_quotient_kernel low larger _ hc (ha.sub hwa) hq
  exact (sub_add_cancel z w) ▸ AddSubgroup.add_mem _ hb hw

theorem active_step (low : Lower n r p)
    (kill : ∀ (M : Marks) [Nonempty M.B], Kill n r p M)
    (M : Marks) [Nonempty M.B] : ActiveFill n r p M := by
  generalize h : p + 1 - Fintype.card M.B = a
  induction a using Nat.strong_induction_on generalizing M with
  | h a ih =>
    by_cases ht : p < Fintype.card M.B
    · exact many_blocks ht
    apply active_of_quotient low (kill M)
    have hc : Fintype.card (M.plus 1).B = Fintype.card M.B + 1 := by
      change Fintype.card (Option M.B) = _
      exact Fintype.card_option
    let : Nonempty (M.plus 1).B := ⟨none⟩
    exact ih (p+1 - Fintype.card (M.plus 1).B) (by omega) (M.plus 1) rfl

#print axioms active_step

end HTRange
