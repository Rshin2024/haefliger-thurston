import FiniteDirect.RecoveryConeMatch
import FiniteDirect.HurConeChains
import FiniteDirect.StripHomology

/-!
# Centered transverse germs admit coherent cones through the filling range

A cone is constructed one degree at a time. The front is the original
simplex and the sides are the previously chosen cones on its faces.
Only finitely many terms enter each resulting integral chain identity.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery

open FiniteOrderTools
open FiniteTransport FiniteTransport.Box

variable {n k N : ℕ}

namespace Cone

abbrev Op (n k : ℕ) := Cell n k → Cell n (k+1)

def Front (c : Op n k) : Prop :=
  ∀ x, Box.pull (0 : Fin (k+2)).succAbove (c x) = x

def Side (d : Op n (k+1)) (c : Op n k) : Prop :=
  ∀ (i : Fin (k+2)) x, Box.pull i.succ.succAbove (d x) = c (Box.pull i.succAbove x)

def faces (c : Op n k) (x : Cell n (k+1)) : Fin (k+3) → Cell n (k+1) :=
  Fin.cases x (fun i => c (Box.pull i.succAbove x))

theorem faces_zero (c : Op n k) (x : Cell n (k+1)) : faces c x 0 = x := rfl

theorem faces_succ (c : Op n k) (x : Cell n (k+1)) (i : Fin (k+2)) :
    faces c x i.succ = c (Box.pull i.succAbove x) := by simp [faces]

/-- Zero-dimensional face tests coincide since there is a single vertex. -/
theorem base (c : Op n 0) (x : Cell n 1) : Compatible (faces c x) := by
  obtain ⟨b,h⟩ := Box.reduced (center n)
  intro i v
  exact (h _).trans (h _).symm

theorem sides_fit {c : Op n k} {d : Op n (k+1)} (front : Front d) (side : Side d c)
    (x : Cell n (k+2)) : Compatible (faces d x) := by
  intro i v
  cases i using Fin.cases with
  | zero =>
    rw [faces_zero, Fin.zero_succAbove, Fin.predAbove_right_zero, faces_succ, front]
  | succ i =>
    cases v using Fin.cases with
    | zero =>
      rw [faces_succ,front,Fin.succ_succAbove_zero,faces_zero,Fin.predAbove_zero_succ]
    | succ j =>
      rw [faces_succ,Fin.succ_succAbove_succ,Fin.succ_predAbove_succ,faces_succ,
        side,side,Box.pull_comp,Box.pull_comp]
      exact congrArg (fun v => c (Box.pull v x))
        (funext (Fin.succAbove_succAbove_succAbove_predAbove i j)).symm

theorem step (c : Op n k) (hc : ∀ x, Compatible (faces c x)) (h : Fill n (k+1)) :
    ∃ d : Op n (k+1), Front d ∧ Side d c := by
  choose d hd using fun x => h (faces c x) (hc x).matches
  exact ⟨d,fun x => (hd x 0).trans (faces_zero c x),
    fun i x => (hd x i.succ).trans (faces_succ c x i)⟩

theorem operators (h : ∀ j ≤ k, Fill n j) :
    ∃ c : Op n k, Front c ∧ ∀ x, Compatible (faces c x) := by
  induction k with
  | zero =>
    let c : Op n 0 := fun _ => Box.zero (center n) 1
    obtain ⟨_,hb⟩ := Box.reduced (center n)
    exact ⟨c,fun x => (hb _).trans (hb x).symm, base c⟩
  | succ k ih =>
    obtain ⟨c,_,hc⟩ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    obtain ⟨d,hf,hs⟩ := step c hc (h _ le_rfl)
    exact ⟨d,hf,sides_fit hf hs⟩

end Cone

/-- Integral positive-degree acyclicity of the actual germ object.
No assumption about homology or a comparison map occurs in Fill. -/
theorem acyclic_at_center (h : ∀ k : ℕ, k ≤ N → Fill n k) :
    Strip.Acyclic (Box.obj (center n)) N := by
  apply ((Box.obj (center n)).acyclic_iff N).mpr
  intro j hj hN
  cases j with
  | zero => exact False.elim (lt_irrefl _ hj)
  | succ k =>
    obtain ⟨c,_,hc⟩ := Cone.operators (n:=n) (k:=k)
      (fun i hi => h i (hi.trans (Nat.le_of_succ_le hN)))
    obtain ⟨d,hf,hs⟩ := Cone.step c hc (h _ hN)
    exact Hur.ConeChains.vanish (X:=(Box.obj (center n)).simplicial) (k:=k) d c hf hs

/-- The optional degree-zero premise is automatic, also for a witness
construction which only supplies positive-dimensional fillings. -/
theorem cone_fill_zero (n : ℕ) : Fill n 0 := by
  obtain ⟨_,hb⟩ := Box.reduced (center n)
  intro u _
  exact ⟨Box.zero (center n) 1,fun i => (hb _).trans (hb (u i)).symm⟩

theorem acyclic_at_center_of_positive
    (h : ∀ k : ℕ, 0 < k → k ≤ N → Fill n k) :
    Strip.Acyclic (Box.obj (center n)) N := by
  apply acyclic_at_center
  intro k hk
  rcases k with _|k
  · exact cone_fill_zero n
  · exact h _ (Nat.succ_pos _) hk

end FiniteDirect.Recovery

#print axioms FiniteDirect.Recovery.Compatible.matches
#print axioms FiniteDirect.Recovery.acyclic_at_center
