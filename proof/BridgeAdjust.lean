import BridgeLeading

/-! Extending the partial cone differential on the next total degree. -/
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

variable {j : J} (e : l j = 0) (f : Valid Y h g r) (u : Keeps j X g)


def adjusted (X : Matrix (shape G) h) (j : J) (g : I × J → Col (I × J) G) (a : I × J) :=
  trial Y X j a - L.repair h g (old h a) (run h l g (trial Y X j a))

include e u

lemma adjusted_keeps : Keeps j X (L.adjusted X j g) := by
  intro i
  have w : trial Y X j (i,j) = insertAt j (X.row i) := trial_keeps Y X j i
  rw [adjusted,w,←u i,u.cycle e,repair_zero,sub_zero,u i]

include f

lemma adjusted_prior : Below h Y (L.adjusted X j g) := by
  intro a
  rw [adjusted,sub_right_comm]
  exact AddSubgroup.sub_mem _ (trial_prior Y X e a)
    (L.repair_old f.prior (trial_old Y X e f.prior u a) _)

omit u in
lemma adjusted_wt : Weights (shape G) (ht h l) (L.adjusted X j g) := by
  intro a
  have t := trial_wt Y X e a
  rw [adjusted]
  by_cases k : ht h l a-1=0
  · rw [k] at t ⊢
    rw [run,total_bottom f.dec t,repair_zero,sub_zero];exact t
  · have p := L.repair_grade f.dec f.wt (total_graded f.dec f.wt t) (old h a)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr k)] at p
    exact AddSubgroup.sub_mem _ t p

omit u in
lemma adjusted_small : Decreases (ht h l) (L.adjusted X j g) := by
  intro a
  by_cases t : ht h l a=0
  · have w := trial_dec Y X e a
    rw [t] at w
    rw [adjusted,low_zero w,map_zero,repair_zero,sub_zero];exact AddSubgroup.zero_mem _
  have w := depth (L.adjusted_wt (X:=X) e f a)
  rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr t)] at w

theorem adjusted_cycle {a : I × J} (b : ht h l a ≤ r) :
    run h l g (L.adjusted X j g a) = 0 := by
  have t := trial_wt Y X e a
  rw [adjusted]
  by_cases k : ht h l a-1 = 0
  · rw [k] at t
    have z : run h l g (trial Y X j a) = 0 := total_bottom f.dec t
    rw [z,repair_zero,sub_zero,z]
  · have s := low_mono b (trial_dec Y X e a)
    have q : run h l g (run h l g (trial Y X j a)) = 0 :=
      total_sq f.dec f.wt f.sq s
    rw [map_sub,L.fill (z:=run h l g (trial Y X j a)) f (total_graded f.dec f.wt t) (by omega)
      (trial_old Y X e f.prior u a) q,sub_self]

end Acyclic
end HaefligerThurston.Wall.Tuples.Bridge
