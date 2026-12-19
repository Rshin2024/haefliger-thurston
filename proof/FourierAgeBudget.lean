import FourierAgeTicket
/-!
# The cumulative age estimate on the changed differential and comparison
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {R : Scale (Actual ι)} {S : Tags I} {V : Tags J}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)}


variable {b' : Mark Y} {A : Contraction b'} {g : Grades h ν} {q : I × J}

lemma unit_charge (g : Grades h ν) (i : I) (j : J) (hj : l j = 0) :
    Paid (updated Z ν U) (ν+1) C ((g.raise l).val (i,j)) (g.val i) 1 := by
  apply Paid.unit
  intro m
  by_cases e : m<ν
  · simp [Grades.raise,e]
  · simpa [Grades.raise,e,ht,hj] using g.le i m

theorem budget (localA : R.Local A V p) (hasRoom : R.Room p)
    (oldRows : R.Rows S h (fun _ => false) X.row p 0)
    (oldPay : Old X S Z g C p D) (source : Source R D U)
    (cost : 2^D≤C) (v : ht h l q < p) (a : (joint S V).ok k q)
    (d : k+Scale.expense p ≤ D) :
    (change X A).compare (node (Actual ι) q) ∈
        PaidAt (updated Z ν U) (ν+1) C ((g.raise l).val q) g.val ∧
    (change X A).matrix.row q ∈
        PaidAt (updated Z ν U) (ν+1) C ((g.raise l).val q) (g.raise l).val := by
  obtain ⟨x,y⟩ := Rule.changed localA hasRoom oldRows (oldPay.paid source) v a d
  have he := (Nat.pow_le_pow_right (by decide : 0<2) d).trans cost
  constructor
  · intro t ht b hb
    have hu : Ticket Z U ν C (g.val q.1) (g.val t.1) (k+Scale.expense p) b := full_mem x ht b hb
    rcases Rule.comparison_degree X A q.1 q.2 ht with drop|⟨e,f,r⟩
    · exact Ticket.backRow (u:=q) hu he drop
    rw [r] at hb
    rw [e,List.mem_singleton.mp hb]
    exact unit_charge g _ _ f
  · intro t ht b hb
    have hu : Ticket Z U ν C (g.val q.1) (g.val t.1.1) (k+Scale.expense p) b := full_mem y ht b hb
    exact Ticket.newRow (u:=q) (v:=t.1) hu he (Rule.pin_drop ((change X A).matrix.small q) ht)

theorem reserve {M : ℕ} (localA : R.Local A V p) (hasRoom : R.Room p)
    (oldRows : R.Rows S h (fun _ => false) X.row p 0)
    (oldPay : Old X S Z g C p D) (source : Source R D U)
    (cost : 2^D≤C) (d : M+Scale.expense p ≤ D) :
    Old (change X A).matrix (joint S V) (updated Z ν U) (g.raise l) C (p-1) M := by
  intro k i e a v
  by_cases hp : p=0
  · have h₀ := (change X A).matrix.small i
    rw [show ht h l i=0 by omega] at h₀
    rw [low_zero h₀];exact AddSubgroup.zero_mem _
  exact (budget localA hasRoom oldRows oldPay source cost (by omega) a (by omega)).2

def motions (R : Scale (Actual ι)) (D : ℕ) :=
  {g | ∃ a, R.near D false a 1 ∧ Mix.pick a = g}

lemma source {z : Mix.Profile} {P : Wall.Price} {H : Radius}
    [DecidableEq ι] {s : Schedule ι H n} (v : Mix.Guard s U z P D) :
    Source v.scale D (motions v.scale D) := by
  intro a e
  exact ⟨Mix.pick a,⟨a,e,rfl⟩,(v.final le_rfl e).left.projection⟩

end HaefligerThurston.Fourier.Tower.Age
