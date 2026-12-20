import FirstOrder.PMatrix
import Mathlib.Algebra.Module.BigOperators

/-! The local row identity makes the horizontal operator square to zero. -/
namespace HTFirst.Horizontal

theorem gather_sq {T G : Type} [AddCommGroup G] (D : Horizontal T) (x : T → G) :
    D.gather (D.gather x) = 0 := by
  classical
  funext v
  let A := (D.incoming v).biUnion D.incoming
  have outside (t u : T) (h : t ∉ D.incoming u) : D.row t u = 0 :=
    by_contra fun hn => h (D.covers t u hn)
  have coeff (t : T) : ∑ u ∈ D.incoming v, D.row u v * D.row t u = 0 := by
    refine Eq.trans ?_ (D.sq t v)
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro u _ hu
      rw [Finsupp.notMem_support_iff.mp hu, mul_zero]
    · intro u _ hu
      rw [outside u v hu, mul_zero]
    · intro u _ _
      exact mul_comm _ _
  have expand (u : T) (hu : u ∈ D.incoming v) :
      D.row u v • D.gather x u = ∑ t ∈ A, (D.row u v * D.row t u) • x t := by
    rw [gather_apply, Finset.smul_sum]
    simp only [smul_smul]
    refine Finset.sum_subset (fun t ht => Finset.mem_biUnion.mpr ⟨u, hu, ht⟩) ?_
    intro t _ ht
    rw [outside t u ht, mul_zero, zero_smul]
  rw [gather_apply, Finset.sum_congr rfl expand, Finset.sum_comm, Pi.zero_apply]
  exact Finset.sum_eq_zero fun t _ => by rw [← Finset.sum_smul, coeff t, zero_smul]

end HTFirst.Horizontal
