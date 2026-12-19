import BridgeAdjust

/-! Construct the entire differential on the cone. Old rows are
unchanged, new rows have the prescribed leading part. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

namespace Acyclic
variable (L : Acyclic Y)

variable {g : I × J → Col (I × J) G}


variable (X : Matrix (shape G) h)
open scoped Classical

def layers (j : J) : ℕ → I × J → Col (I × J) G
  | 0 => trial Y X j
  | n+1 => fun a => if ht h l a = n
    then L.adjusted X j (layers j n) a else layers j n a

variable {j : J} (e : l j = 0)

lemma next (n : ℕ) (a : I × J) : L.layers X j (n+1) a =
    if ht h l a = n then L.adjusted X j (L.layers X j n) a else L.layers X j n a := rfl

lemma fixed {a : I × J} (v : ht h l a < n) :
    L.layers X j (n+1) a = L.layers X j n a := by rw [L.next,ite_eq_right v.ne]

lemma stable {a : I × J} (v : ht h l a < n) (t : n ≤ m) :
    L.layers X j m a = L.layers X j n a := by
  induction m,t using Nat.le_induction with
  | base => rfl
  | succ k l ih => rw [L.fixed X (v.trans_le l),ih]

include e

theorem correct (n : ℕ) : Valid Y h (L.layers X j n) n ∧ Keeps j X (L.layers X j n) := by
  induction n with
  | zero =>
    exact ⟨⟨trial_dec Y X e,trial_wt Y X e,trial_prior Y X e,fun _ a => (Nat.not_lt_zero _ a).elim⟩,
      trial_keeps _ _ _⟩
  | succ n ih =>
    obtain ⟨v,k⟩ := ih
    have d : Decreases (ht h l) (L.layers X j (n+1)) := by
      intro a
      rw [L.next]
      split
      · exact L.adjusted_small e v a
      · exact v.dec a
    refine ⟨⟨d,?_,?_,?_⟩,?_⟩
    · intro a
      rw [L.next]
      split
      · exact L.adjusted_wt e v a
      · exact v.wt a
    · intro a
      rw [L.next]
      split
      · exact L.adjusted_prior e v k a
      · exact v.prior a
    · intro a t
      rw [total_same _ (g':=L.layers X j n) (h:=ht h l)
        (fun _ b => L.fixed X b) (low_mono (Nat.le_of_lt_succ t) (d a))]
      rw [L.next]
      split
      · exact L.adjusted_cycle e v k (Nat.le_of_lt_succ t)
      · exact v.sq a (by omega)
    · intro i
      rw [L.next]
      split
      · exact L.adjusted_keeps e k i
      · exact k i

end Acyclic
end HaefligerThurston.Wall.Tuples.Bridge
