import Orbit.Base
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Order.Preorder.Finite

/-! The leading term of the higher chain rule. -/
noncomputable section
namespace HTOrbit

/-- Only the partition into singleton blocks contributes an outer derivative
of full order. Its ordered maxima exhaust the underlying finite ordinal. -/
theorem length_lt_of_ne_atomic {m : ℕ} (p : OrderedFinpartition m)
    (hp : p ≠ OrderedFinpartition.atomic m) : p.length < m := by
  refine lt_of_le_of_ne p.length_le fun h => hp ?_
  rcases p with ⟨l, s, pos, e, es, ps, disj, cov⟩
  change l = m at h
  subst l
  have hmax (i : Fin m) : e i ⟨s i - 1, Nat.sub_one_lt_of_lt (pos i)⟩ = i :=
    congrFun ps.eq_id i
  have he (i : Fin m) (j : Fin (s i)) : e i j = i := by
    by_contra hne
    have hd : Disjoint (Set.range (e i)) (Set.range (e (e i j))) :=
      disj (Set.mem_univ _) (Set.mem_univ _) (Ne.symm hne)
    exact Set.disjoint_left.mp hd (Set.mem_range_self j) ⟨_, hmax (e i j)⟩
  have hs : s = fun _ => 1 := by
    funext i
    have hi := pos i
    by_contra hne
    have eq : (⟨0, hi⟩ : Fin (s i)) = ⟨1, by omega⟩ :=
      (es i).injective (by rw [he, he])
    exact Nat.zero_ne_one (congrArg Fin.val eq)
  subst s
  have heq : e = fun i _ => i := funext fun i => funext (he i)
  subst e
  rfl

/-- Evaluating the singleton summand gives the ordinary multilinear pullback. -/
theorem atomic_eval {d : Shape} {m : ℕ} (f : E d → ℝ) (g : E d → E d)
    (x : E d) (v : Fin m → E d) :
    ((ftaylorSeries ℝ f (g x)).compAlongOrderedFinpartition (ftaylorSeries ℝ g x)
      (OrderedFinpartition.atomic m)) v =
        iteratedFDeriv ℝ m f (g x) (fun j => fderiv ℝ g x (v j)) := by
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply]
  change iteratedFDeriv ℝ m f (g x) (fun j => iteratedFDeriv ℝ 1 g x (fun _ => v j)) = _
  congr 1
  funext j
  rw [iteratedFDeriv_one_apply]

end HTOrbit
