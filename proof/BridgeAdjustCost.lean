import BridgeTrialCost

/-! A row correction makes a number of increases depending on the
largest total degree and the preceding row allowance. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
     {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}

open Relative
variable {Y : Matrix (shape G) l} {W : Acyclic Y} {w : Col (I × J) G}
    {t s : Pin (I × J) G}

variable {g : I × J → Col (I × J) G}

variable {X : Matrix (shape G) h} {b' : Mark Y} {A : Contraction b'}
    (lcl : R.Local A V p) (room : R.Room p)
    (prior : R.Rows S h (fun _ => false) X.row p 0)


def updated (p v : ℕ) :=
  correctionCost p + v+3 + (advance (correctionCost p) v+1)*p + 1

namespace Local

include lcl room prior

theorem adjusted {g : I × Option J → Col (I × Option J) G}
    (w : Acyclic.Valid (coneMatrix b') h g r) (q : Keeps none X g)
    (t : R.prescription S V h l g p v) :
    R.prescription S V h l ((localData A).adjusted X none g) p (updated p v) := by
  rintro k ⟨i,_|j⟩ e a
  · have z := (localData A).adjusted_keeps (show rank l none=0 from rfl) q i
    have u := lcl.trial room prior k (i,none) e a
    rw [z]
    rw [Acyclic.trial_keeps _ _ _ i] at u
    exact u.inc (by unfold updated;omega)
  · have c := unrestricted (lcl.trial room prior k (i,some j) e a)
    by_cases i0 : h i=0
    · rw [Acyclic.adjusted,show old h (i,some j)=0 from i0,Acyclic.repair,sub_zero]
      exact grant (c.inc (by unfold updated;omega))
    have y := t.many_d w.dec c room (by omega)
    have b : h i+(l j+1) ≤ p := e
    have f := (lcl.sweep room).cost t room w.dec y (show ht h (rank l) (i,some j)-1-1 < p by
      dsimp [ht,rank];omega) (h i)
    rw [show ht h (rank l) (i,some j)-1-1+1=ht h (rank l) (i,some j)-1 by
      dsimp [ht,rank];omega] at f
    have hp := Nat.mul_le_mul_left (advance (correctionCost p) v+1) (show h i ≤ p by omega)
    have g' := (c.inc (show k+correctionCost p ≤ k+correctionCost p+v+3+
      (advance (correctionCost p) v+1)*h i by omega)).sub f
    exact grant (g'.inc (by unfold updated;omega))

end Local
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
