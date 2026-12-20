import RowsStage
import Mathlib.Data.Nat.Find

/-! A common schedule valid for all rows with the same initial
length. The boundary between two stages contributes no extra move. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite

variable (B : Book) (m : ℕ)

def length : ℕ → ℕ
  | 0 => m
  | i+1 => output B (length i)

def span (i : ℕ) := width B (length B m i)
def time (i : ℕ) := duration B (length B m i)

def first : ℕ → ℕ
  | 0 => 0
  | i+1 => first i + time B m i

def level (r : ℕ) := Nat.findGreatest (fun i => first B m i ≤ r) r
def offset (r : ℕ) := r - first B m (level B m r)

lemma increasing : StrictMono (first B m) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [first]
  exact Nat.lt_add_of_pos_right (duration_pos ..)

lemma first_ge (i : ℕ) : i ≤ first B m i := (increasing B m).id_le _

lemma level_eq {i r : ℕ} (h : first B m i ≤ r) (k : r < first B m (i+1)) : level B m r = i := by
  have a : i ≤ level B m r := Nat.le_findGreatest ((first_ge B m i).trans h) h
  have b : first B m (level B m r) ≤ r :=
    Nat.findGreatest_spec (P:=fun i => first B m i ≤ r) (Nat.zero_le r) (Nat.zero_le r)
  have c : level B m r < i+1 := (increasing B m).lt_iff_lt.mp (b.trans_lt k)
  omega

lemma lower (r : ℕ) : first B m (level B m r) ≤ r :=
  Nat.findGreatest_spec (P:=fun i => first B m i ≤ r) (Nat.zero_le r) (Nat.zero_le r)

lemma upper (r : ℕ) : r < first B m (level B m r + 1) := by
  by_contra! h
  have le := (first_ge B m _).trans h
  have b : level B m r + 1 ≤ level B m r := Nat.le_findGreatest le h
  omega

lemma split_row (r : ℕ) : first B m (level B m r) + offset B m r = r :=
  Nat.add_sub_of_le (lower _ _ _)

lemma offset_lt (r : ℕ) : offset B m r < time B m (level B m r) := by
  have h := upper B m r
  rw [first] at h
  have e := split_row B m r
  omega

lemma first_level (i : ℕ) : level B m (first B m i) = i :=
  level_eq _ _ le_rfl ((increasing B m) (Nat.lt_succ_self _))

variable {G : Type} [Group G] {A : ℕ → G → Prop} {u : ℕ → Word G}

structure Schedule (A : ℕ → G → Prop) (u : ℕ → Word G) where
  p : ℕ → ℕ → Word G
  start : ∀ i, p i 0 = u i
  finish : ∀ i, ∀ j ≥ time B m i, p i j = u (i+1)
  safe : ∀ i j, Safe (A i) (span B m i) (p i j)
  step : ∀ i j, Step B.rules (A i) (p i j) (p i (j+1))

namespace Schedule
variable {B m} (L : Schedule B m A u)
def row (r : ℕ) := L.p (level B m r) (offset B m r)

lemma at_first (i : ℕ) : L.row (first B m i) = u i := by
  rw [row,offset,first_level,Nat.sub_self,L.start]

lemma at_zero : L.row 0 = u 0 := L.at_first 0

lemma next (r : ℕ) : L.row (r+1) = L.p (level B m r) (offset B m r+1) := by
  let i := level B m r
  have h : first B m i ≤ r := lower B m r
  have k : r < first B m (i+1) := upper B m r
  by_cases e : r+1 = first B m (i+1)
  · have he : time B m i ≤ offset B m r + 1 := by
      rw [first] at e
      change _ ≤ r-first B m i+1
      omega
    rw [e,L.at_first,L.finish _ _ he]
  · have a := level_eq B m (i:=i) (r:=r+1) (by omega) (by omega)
    rw [row,offset,a]
    change L.p i _ = L.p i (r-first B m i+1)
    rw [show r+1-first B m i = r-first B m i+1 by omega]

lemma at_step (r : ℕ) :
    Step B.rules (A (level B m r)) (L.row r) (L.row (r+1)) := by
  rw [L.next]
  exact L.step _ _

lemma at_safe (r : ℕ) :
    Safe (A (level B m r)) (span B m (level B m r)) (L.row r) := L.safe _ _

lemma after_safe (r : ℕ) :
    Safe (A (level B m r)) (span B m (level B m r)) (L.row (r+1)) := by
  rw [L.next]
  exact L.safe _ _

lemma constant (r : ℕ) : val (L.row r) = val (u 0) := by
  induction r with
  | zero => rw [L.at_zero]
  | succ r ih => exact (L.at_step r).1.symm.trans ih

end Schedule
end HaefligerThurston.Rows
