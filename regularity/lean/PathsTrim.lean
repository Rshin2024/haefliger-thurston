import PathsGuideResult
import PathsJointCodec

/-!
# Retaining just the active height range

Rows at unused objects can be zeroed on the original index type.
Closure of the retained objects under incidences gives the matrix
equation and leaves every input-supported boundary unchanged.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {h : I → ℕ} {X : Matrix L h} {keep live : I → Prop} {i j : I}

def Closed (X : Matrix L h) (live : I → Prop) :=
  ∀ i, live i → ∀ j ∈ (X.row i).support, live j

namespace Closed
variable (a : Closed X live)

def row (X : Matrix L h) (live : I → Prop) (i : I) := if live i then X.row i else 0

lemma flat (a : Closed X live) (i : I) :
    total D h (row X live) (row X live i) = 0 := by
  by_cases e : live i
  · have eq : extend (row X live) (X.row i) = extend X.row (X.row i) := by
      apply each_eq
      intro j hj
      rw [extend_single,extend_single,row,ite_eq_left (a _ e j hj)]
    rw [row,ite_eq_left e,total,AddMonoidHom.add_apply,eq]
    exact X.flat i
  rw [row,ite_eq_right e,map_zero]

def trim (a : Closed X live) : Matrix L h where
  row := row X live
  small i := by
    rw [row];split
    · exact X.small _
    exact AddSubgroup.zero_mem _
  homogeneous i := by
    rw [row];split
    · exact X.homogeneous _
    exact AddSubgroup.zero_mem _
  flat := flat a

lemma row_eq (u : live i) : a.trim.row i = X.row i := ite_eq_left u

lemma row_empty (u : ¬live i) : a.trim.row i = 0 := ite_eq_right u

lemma active (e : j ∈ (a.trim.row i).support) : live i := by
  by_contra n
  rw [a.row_empty n,Finsupp.support_zero] at e
  exact Finset.notMem_empty _ e

lemma prior (e : j ∈ (a.trim.row i).support) : j ∈ (X.row i).support := by
  rwa [a.row_eq (a.active e)] at e

lemma target (e : j ∈ (a.trim.row i).support) : live j := a i (a.active e) j (a.prior e)

lemma visible (v : Visible X keep) : Visible a.trim keep := by
  refine ⟨v.bottom,fun h => v.edge (a.prior h),?_⟩
  intro i y e
  by_cases u : live i
  · rw [a.row_eq u];exact v.aug i y e
  rw [a.row_empty u,Finsupp.support_zero,Finset.sum_empty]

lemma nearby {lev : I → ℕ} {c : ℕ} (w : Nearby X lev c) : Nearby a.trim lev c :=
  fun i j e => w i j (a.prior e)

lemma run (W : Left L M) {u : I →₀ M} (e : u ∈ held M live) :
    W.run a.trim u = W.run X u := by
  apply each_eq
  intro i hi
  rw [W.run_single,W.run_single,a.row_eq (e _ hi)]

lemma filling {n : ℕ} {lev : I → ℕ} {u : ℕ → I →₀ M} {z : I →₀ M}
    (W : Left L M) (e : ∀ k, u k ∈ held M live)
    (f : Filling lev (W.totalGrade h n) (W.run X) u z) :
    Filling lev (W.totalGrade h n) (W.run a.trim) u z :=
  ⟨f.degree,f.stable,fun k i hi => by rw [a.run W (e k)];exact f.edge _ _ hi⟩

end Closed
end HaefligerThurston.Paths
