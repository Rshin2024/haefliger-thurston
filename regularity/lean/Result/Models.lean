import Result.Main
import Audit.Main

/-! # The ordinary composable-string presentation

These versions include the zero codimension endpoint. The fiber used
in Result.Main is unchanged. Its independent comparison with the
ordinary strings is in Audit.Comparison. -/
noncomputable section
namespace RegularityProfile
open scoped Topology

theorem zero_contractible (r : ℕ∞) (hr : 1 ≤ r) :
    ContractibleSpace (Fiber r hr 0) :=
  @Audit.framed_zero_contractible ⟨r,hr⟩

theorem zero_extends (r : ℕ∞) (hr : 1 ≤ r) (i : ℕ) (f : C(Sphere i,Fiber r hr 0)) :
    Bounds f := by
  obtain ⟨x,h⟩ := (contractible_iff_id_nullhomotopic _).mp (zero_contractible r hr)
  exact bounds_of_null (x := x) (h.comp (ContinuousMap.Homotopic.refl f))

theorem with_zero (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ x : Fiber r hr n, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔
      n ≤ 1 ∨ r = 1 ∨ r = ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact iff_of_true (@Audit.through_zero ⟨r,hr⟩) (.inl (by decide))
  rw [every_pair n hn r hr, show n ≤ 1 ↔ n = 1 by omega]

theorem string_criterion (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ x : @Audit.StringFiber ⟨r,hr⟩ n, ∀ i : ℕ, i ≤ 2*n →
      Subsingleton (π_ i (@Audit.StringFiber ⟨r,hr⟩ n) x)) ↔
      n ≤ 1 ∨ r = 1 ∨ r = ⊤ :=
  (@Audit.through_all_points ⟨r,hr⟩ n).symm.trans (with_zero n r hr)

theorem string_spheres (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ i : ℕ, i ≤ 2*n → ∀ f : C(Sphere i, @Audit.StringFiber ⟨r,hr⟩ n), Bounds f) ↔
      n ≤ 1 ∨ r = 1 ∨ r = ⊤ := by
  have e : (∀ i : ℕ, i ≤ 2*n → ∀ f : C(Sphere i, @Audit.StringFiber ⟨r,hr⟩ n), Bounds f) ↔
      (∀ i : ℕ, i ≤ 2*n → ∀ f : C(Sphere i,Fiber r hr n), Bounds f) :=
    forall_congr' fun i => imp_congr_right fun _ => (@Audit.sphere_strings ⟨r,hr⟩ n i).symm
  apply e.trans
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact iff_of_true (fun i _ => zero_extends r hr i) (.inl (by decide))
  rw [show n ≤ 1 ↔ n = 1 by omega]
  exact sphere_pair n hn r hr

#print axioms zero_contractible
#print axioms zero_extends
#print axioms with_zero
#print axioms string_criterion
#print axioms string_spheres
#print axioms Audit.stringFiberHomeo
#print axioms Audit.forget_strings

end RegularityProfile
