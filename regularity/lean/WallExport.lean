import WallBucket

/-! Consequences of a uniform strided cost for the actual tuple
transfer bounds. Only a fixed increase of the step count is needed. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Test
open Pool
variable {x : Col I B} {C : Cluster B}


lemma width_shift (M k p t d : ℕ) :
    allowance M k * (M+2)^t ≤ allowance M (k+spread d p t) := by
  unfold allowance
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have e : 2^k ≤ 2^(k+(d+d*t+p+t)) := Nat.pow_le_pow_right (by decide) (by omega)
  have g : t ≤ 2^(k+(d+d*t+p+t)) := (show t ≤ k+(d+d*t+p+t) by omega).trans
    Nat.lt_two_pow_self.le
  rw [spread,←Nat.add_assoc,pow_succ]
  omega

namespace Grid
variable (e : S.Grid C d)
include e

lemma pack_item (M : ℕ) (u : n ≤ p) (b : S.item h (bucket d k+t) n x) :
    (C.pool (poly M)).cell (S.labels h p d) (k+spread d p t) x := by
  obtain ⟨i,a,j,c,⟨U,g,v⟩,q,rfl⟩ := b
  have w : j ≤ k+spread d p t := by unfold spread;omega
  exact ⟨i,a,⟨by omega,S.weaken (new_bucket d p t k e.pos) c⟩,
    ⟨U,j,C.weaken (spread_le d p t k) ((e.equiv _ _).mp g),w.trans Nat.lt_two_pow_self.le,v⟩,rfl⟩

lemma export_rows (a : S.limited h Y.row M p t) :
    (C.pool (poly M)).rows (S.labels h p d) Y.row (spread d p t) := by
  intro k i c
  have w := a (bucket d k) i c.1 c.2
  have b := Terms.relax w (fun _ => e.pack_item M ((Nat.sub_le _ 1).trans c.1))
  exact b.enlarge ((Nat.le_mul_of_pos_left _ ((pricing M).one k)).trans (width_shift _ _ _ _ _))

lemma export_fill {u : Y.Filler} (a : S.quick Y u M p t) :
    (C.pool (poly M)).fast (S.labels h p d) Y u (spread d p t) := by
  intro n l k z b v
  have r := e.recover v b
  apply Terms.enlarge _ (width_shift M k p t d)
  apply r.map
  exact fun x hx => Terms.relax (a _ n l.le _ hx) (fun _ => e.pack_item M l)

end Grid
end Test
end HaefligerThurston.Wall.Tuples
