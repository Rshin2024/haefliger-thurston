import Pair.GFacts
import Pair.GRank
import Pair.GSpheres
import Endpoint.ESphere

/-! # Combining the strict two-color range with the higher-color family -/
noncomputable section
namespace HTPair.G
open Cardinal
open scoped Topology

private theorem from_shape (d : Shape) (h : M.IndependentFamily d) :
    Facts d.n (d.d+1) (d.n+d.p) := by
  have many := joint_many h
  have low := low_all d
  refine ⟨?_,rank low many,rank_Q low h,free low many,sing_rank low many,
    many_spheres low many⟩
  intro x
  obtain ⟨L,hL⟩ := free low many x
  exact ⟨low x,(Additive.toMul.injective.comp hL).nontrivial,cardinal low many x⟩

theorem small_dimension (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r)
    (hn : 1 ≤ n) (lo : n < 2*(r-1)) : Facts n r (n+2) := by
  cases r with
  | zero => omega
  | succ d =>
    let s : Shape := ⟨n,d,by omega,lo,hn⟩
    exact from_shape s (h s)

private theorem rewrite_low (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r)
    (hn : 1 ≤ n) (lo : n < 2*(r-1)) (k : ℕ) [Nontrivial (Fin k)]
    (hk : k = n+2) : Facts n r k := by
  subst k
  exact small_dimension h n r hr hn lo

theorem combined (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Facts n r (firstDegree n r) := by
  rcases lt_or_ge n (2*(r-1)) with lo|hi
  · have he : firstDegree n r = n+2 := congrArg (n+·) (firstPlotDegree_low n r hr hn lo)
    exact rewrite_low h n r hr hn lo _ he
  exact large_dimension n r _ hr hi (congrArg (n+·) (firstPlotDegree_high n r hr hi))

#print axioms combined
end HTPair.G
