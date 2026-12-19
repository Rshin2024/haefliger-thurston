import BridgeWalk
import Mathlib.Data.Fintype.Card

/-! If the directed links all start in a finite set S, every
connected pair is joined by at most 2 |S| links. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open scoped Classical
variable {D : Type} {R : D → D → Prop} {u v y z : D} {n m k : ℕ}

namespace Walk

lemma site (a : Walk R u v n) (h : k < n)
    {S : Finset D} (e : ∀ x y, R x y → x ∈ S) :
    ∃ s : S, ∃ d : ℕ, k ≤ d ∧ d ≤ k+1 ∧ Walk R u s.val d ∧ Walk R s.val v (n-d) := by
  obtain ⟨x,y,l,r,t⟩ := a.cut h
  rcases r with q|q
  · refine ⟨⟨x,e x y q⟩,k,le_rfl,Nat.le_succ _,l,?_⟩
    rw [show n-k=n-k-1+1 by omega];exact .next (.inl q) t
  · refine ⟨⟨y,e y x q⟩,k+1,Nat.le_succ _,le_rfl,l.append (.next (.inr q) (.nil _)),?_⟩
    rw [show n-(k+1)=n-k-1 by omega];exact t

lemma shortest (a : Walk R u v n) (t : ∀ m, Walk R u v m → n ≤ m)
    {S : Finset D} (e : ∀ x y, R x y → x ∈ S) : n ≤ 2*S.card := by
  by_contra! h
  have d (i : Fin (S.card+1)) : 2*i.val < n := by omega
  choose y g s r l b using fun i => site a (d i) e
  have j : Function.Injective y := by
    intro i k u
    have c := l i
    rw [u] at c
    have v := l k
    rw [←u] at v
    have a₁ := t _ (c.append (b k))
    have a₂ := t _ (v.append (b i))
    have := s i
    have := s k
    have := r i
    have := r k
    have := d i
    have := d k
    apply Fin.ext
    omega
  have u := Fintype.card_le_of_injective y j
  rw [Fintype.card_fin,Fintype.card_coe] at u
  omega

theorem short (a : same R u v) {S : Finset D} (e : ∀ x y, R x y → x ∈ S) :
    ∃ n ≤ 2*S.card, Walk R u v n := by
  obtain ⟨k,t⟩ := a
  have z : ∃ n, Walk R u v n := ⟨k,t⟩
  have w := Nat.find_spec z
  exact ⟨_,shortest w (fun _ => Nat.find_min' z) e,w⟩

end Walk
end HaefligerThurston.Wall.Tuples.Bridge
