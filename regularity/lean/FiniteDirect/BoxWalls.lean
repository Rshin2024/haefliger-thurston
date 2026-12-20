import FiniteDirect.Order
import FiniteDirect.BoxSlabFill

/-!
# One degree of vanishing per free spatial coordinate

The estimate is uniform over all nonempty rectangles with endpoints
varying independently. An interior strip is another such rectangle.
-/
noncomputable section
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip


def walls (l u : Fin n → ℝ) (A : Finset (Fin n)) : Region n :=
  ⟨brick l u, {x | x ∈ brick l u ∧ ∃ j ∈ A, x j = l j ∨ x j = u j}⟩

lemma region_eq (h : R.K = S.K) (g : R.B = S.B) : R = S := by
  cases R
  cases S
  rw [Region.mk.injEq]
  exact ⟨h,g⟩

namespace Slab
variable (D : Slab n) (a b : ℝ)

lemma same : D.plain (D.l D.r) (D.u D.r) = Box.walls D.l D.u D.walls := by
  have hK : D.body (D.l D.r) (D.u D.r) = brick D.l D.u := by
    rw [D.body_eq]
    simp
  apply region_eq hK
  change {x | x ∈ D.body (D.l D.r) (D.u D.r) ∧
    (D.side x ∨ (False ∧ _) ∨ (False ∧ _) ∨ x D.r ∈ (∅ : Finset ℝ))} = _
  rw [hK]
  ext x
  simp [Box.walls,side]

lemma closed : D.region a b True True ∅ = Box.walls
    (Function.update D.l D.r a) (Function.update D.u D.r b) (insert D.r D.walls) := by
  apply region_eq (D.body_eq a b)
  ext x
  simp only [region,Box.walls,Set.mem_ofPred_eq,Finset.notMem_empty,or_false,true_and]
  rw [D.body_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨j,hj,h⟩|h|h)
    · have hn : j ≠ D.r := by rintro rfl; exact D.free hj
      exact ⟨j,Finset.mem_insert_of_mem hj,by simpa only [Function.update_of_ne hn] using h⟩
    · exact ⟨D.r,Finset.mem_insert_self _ _,Or.inl (by rw [Function.update_self,h])⟩
    · exact ⟨D.r,Finset.mem_insert_self _ _,Or.inr (by rw [Function.update_self,h])⟩
  · rintro ⟨j,hj,h⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inr (by simpa only [Function.update_self] using h)
    · have hn : j ≠ D.r := by rintro rfl; exact D.free hj
      exact Or.inl ⟨j,hj,by simpa only [Function.update_of_ne hn] using h⟩

lemma updated_lt (hab : a < b) (j : Fin n) :
    Function.update D.l D.r a j < Function.update D.u D.r b j := by
  by_cases e : j = D.r
  · simpa only [e,Function.update_self] using hab
  · simpa only [Function.update_of_ne e] using D.lt j

end Slab

variable [FiniteDirect.Regularity]

def Last (n : ℕ) : Prop :=
  ∀ l u : Fin n → ℝ, (∀ j, l j < u j) → Acyclic (obj (walls l u Finset.univ)) 1

theorem walls_fill (last : Last n) (ends : ∀ D : Slab n, D.FreeEnds) (j : ℕ)
    (A : Finset (Fin n)) (hA : A.card + j = n) (l u : Fin n → ℝ) (h : ∀ i, l i < u i) :
    Acyclic (obj (walls l u A)) (1+j) := by
  induction j generalizing A l u with
  | zero =>
    have e : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
    subst A
    exact last _ _ h
  | succ j ih =>
    have c : A.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ,Fintype.card_fin]; omega
    obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card c
    let D : Slab n := ⟨l,u,h,r,A,hr⟩
    change Acyclic (obj (walls D.l D.u D.walls)) _
    rw [←D.same]
    apply D.step (ends D) _ (D.lt D.r)
    intro a b hab
    rw [D.closed,show 1+j.succ-1=1+j by omega]
    have he : (insert D.r D.walls).card + j = n := by
      rw [Finset.card_insert_of_notMem D.free]
      change A.card+1+j=n
      omega
    exact ih _ he _ _ (D.updated_lt a b hab)

theorem unit_fill (last : Last n) (ends : ∀ D : Slab n, D.FreeEnds) :
    Acyclic (obj (unitRegion n)) (n+1) := by
  have he : walls (fun _ : Fin n => -1) (fun _ => 1) ∅ = unitRegion n := by
    refine region_eq rfl ?_
    ext x
    simp [walls,unitRegion]
  rw [←he, Nat.add_comm n 1]
  exact walls_fill last ends n ∅ (by simp) _ _ (fun _ => neg_lt_self zero_lt_one)

end FiniteTransport.Box
