import WallCenterTranslate

/-! Every cut uses an admissible centered term, then one call to
the balanced central contraction, then one shuffle. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable {C : Coords Z B G} {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}
open SplitColumns
variable {V : Type} [AddCommGroup V]

variable {S : Test I G} {D : Cluster B} {T : Test I Z} {w f : ℕ}

variable {U : Set G} {a : B} {i : I} {u : Normal Z}

namespace Control
variable (c : C.Control A S D p r w f)
include c

lemma fiber_cost (g : S.cloud.good k U) (hi : S.label k i)
    (t : h i+n+m ≤ p) (v : atom (C.axes U) n u) (b : atom (C.lower '' U) m y) :
    S.list h (k+1) (h i+n+m+1) (w * 2^(p+1)) (C.fiber A (single i u) y) := by
  obtain ⟨l,e,d,rfl⟩ := b
  cases l with
  | nil => simp at e
  | cons a l =>
    obtain ⟨T,j,z⟩ := c.focus k U g a (d a (List.mem_cons_self ..))
    have q := j 0 (h i+n) (by omega) _ (z.center_one hi v h)
    let g' : Col I Z →+ Col I G :=
      ((AddMonoidHom.eval (simplex (a::l))).comp C.stack).comp (shift (C.ref a))
    have b : atom (C.lower '' U) m (simplex (a::l)) := ⟨_,e,d,rfl⟩
    have h' := q.map g' (m:=2^(p+1)) (Q:=S.item h (k+1) (h i+n+m+1)) (by
      intro x v'
      rw [zero_add] at v'
      have a' := z.restore_one v' b
      rw [show h i+n+1+m=h i+n+m+1 by omega] at a'
      exact a'.enlarge (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [fiber,withHead_value]
    exact h'

def innerCost (p w : ℕ) := (p+1)*(w * 2^(p+1))

lemma h0_cost (t : n ≤ p) (v : S.item h k n z) :
    S.list h (k+1) (n+1) (innerCost p w) (C.h0 A z) := by
  obtain ⟨i,x,q,hi,⟨U,g,b⟩,u,rfl⟩ := v
  have y : ∀ x ∈ U, C.split x ∈ (C.axes U ×ˢ (C.lower '' U)) :=
    fun x hx => ⟨⟨x,hx,rfl⟩,⟨x,hx,(C.proj x).symm⟩⟩
  obtain ⟨l,e,d,hx⟩ := pushed_atom y b
  rw [h0,cuts_one,hx,aw_simplex]
  let cost := fun _ : ℕ => w * 2^(p+1)
  have le : (∑ i ∈ Finset.range (q+1), cost i) ≤ innerCost p w := by
    simp only [cost,innerCost,Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Terms.enlarge _ le
  apply cut_count _ _ cost e d
  intro j m a u' hu v' hv
  have r := c.fiber_cost g hi (show h i+j+m ≤ p by omega) hu hv
  rw [show h i+j+m=n by omega] at r
  exact r

lemma h0_many (t : n ≤ p) (v : S.list h k n m z) :
    S.list h (k+1) (n+1) (m*innerCost p w) (C.h0 A z) :=
  v.map _ (fun _ => c.h0_cost t)

end Control
end Coords
end HaefligerThurston.Wall.Tuples
