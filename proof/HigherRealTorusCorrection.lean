import HigherRealTorusResidual

/-! One general matrix pass, with a common multiplicative occurrence
bound affine in the maximum width of an old row. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples Wall Wall.Tuples Wall.Tuples.Tensor
open Wall.Tuples.Paired

variable {G I : Type} [Group G] {h : I → ℕ} {p s n k M l : ℕ}
    {U V W : Set G} {R T Z : Set (G × G)} {S : Set I}
    {X : Matrix (shape G) h} {i : I} {x y : Col I G}

def ratio (p M k : ℕ) := 1 + 2^(p+2)*k + M*2^p*(2^(p+2)*k)

lemma bound_a (l M k : ℕ) (e : s+(n+1)=p) :
    l + l * (2^(n+2)*k) * (M*2^p) ≤ l * ratio p M k := by
  calc
    _ ≤ l + l * (2^(p+2)*k) * (M*2^p) := by
      gcongr
      · decide
      · omega
    _ ≤ _ := by unfold ratio; nlinarith [Nat.zero_le (l*(2^(p+2)*k))]

lemma bound_b (l M k : ℕ) (e : s+(n+1)=p) :
    l * (2^(n+2)*k) + (l + l * (M * (2^p * (2^(n+1)*k)))) ≤ l * ratio p M k := by
  calc
    _ ≤ l * (2^(p+2)*k) + (l + l * (M * (2^p * (2^(p+2)*k)))) := by
      gcongr <;> first | decide | omega
    _ = _ := by unfold ratio;ring

lemma bound_c (l M k : ℕ) (e : s+(n+1)=p) : l*(2^(n+2)*k) ≤ l * ratio p M k :=
  le_trans (Nat.le_add_right _ _) (bound_b l M k e)

lemma still_cycle {w z : Col I G} (e : classes (X.d x) = 0)
    (h : classes (x - X.d w) = classes z) : classes (X.d z) = 0 := by
  rw [← same_class X h,map_sub,X.square,sub_zero,e]

namespace Pass
variable (P : Pass X S p s n M k U W Z T)

include P in
lemma widen (a : Terms (Upper h S p (s+1) Z) l y) :
    Terms (Upper h S p s T) l y := by
  apply a.relax
  rintro _ ⟨i,hi,ie,j,z,hj,hz,rfl⟩
  exact ⟨i,hi,by omega,j,z,hj,hz.weaken P.keep,rfl⟩
include P in
theorem correction (a : Terms (Lower h S p (s+1) U) l x)
    (c : Terms (Upper h S p (s+1) Z) l y) (e : classes (X.d (x+y)) = 0)
    (v : P.mid ⊆ V) :
    ∃ w u z : Col I G,
      Terms (Lower h S (p+1) p V) (l * ratio p M k) w ∧
      Terms (Lower h S p s W) (l * ratio p M k) u ∧
      Terms (Upper h S p s T) (l * ratio p M k) z ∧
      classes ((x+y) - X.d w) = classes (u+z) ∧ classes (X.d (u+z)) = 0 := by
  obtain ⟨x',y',a',c',e'⟩ := P.separate a
  let w := P.applyTop x
  let u := x' - Wall.extend X.row w
  let z := y' + (y - P.applyBoundary (Wall.extend X.row y))
  have eq : classes ((x+y) - X.d w) = classes (u+z) := by
    unfold u z w
    rw [P.step_eq a c e,map_add,map_sub,e']
    simp only [map_add,map_sub]
    abel
  refine ⟨w,u,z,?_,?_,?_,eq,still_cycle e eq⟩
  · apply ((P.filling a).enlarge (bound_c _ _ _ P.degree)).relax
    rintro _ ⟨i,hi,hi',j,t,hj,ht,rfl⟩
    exact ⟨i,hi,by have := P.degree;omega,j,t,hj,ht.weaken v,rfl⟩
  · exact (a'.sub (P.lower_extend (P.filling a))).enlarge (bound_a _ _ _ P.degree)
  · exact (c'.add ((P.widen c).sub (P.upper_extend c))).enlarge (bound_b _ _ _ P.degree)

end Pass
end HaefligerThurston.Prelim
