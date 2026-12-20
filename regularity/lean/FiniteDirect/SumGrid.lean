import FiniteDirect.SumCharge

/-!
# The uncompressed arrays

A row index is a pair (sequence index, row number). A mask may depend
on both components and on the column. The starting column may vary freely
from row to row, including starts at zero.
-/

open scoped Classical commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {F : Type} [Group F]

abbrev Row := ℕ × ℕ
abbrev Grid (F : Type) := Row → ℕ → F
abbrev Cut := Row → ℕ → Prop
abbrev Start := Row → ℕ

def mask (m : Cut) (x : Grid F) : Grid F := fun i j => if m i j then x i j else 1
def away (m : Cut) : Cut := fun i j => ¬m i j
def rows (p : Row → Prop) : Cut := fun i _ => p i
def Band (s : Start) (d : ℕ) : Cut := fun i j => s i ≤ j ∧ j < s i + d
def Slot (s : Start) (k : ℕ) : Cut := fun i j => j = s i + k
def pick (s : Start) (k : ℕ) (x : Grid F) : Grid F :=
  fun i j => if j = s i then x i (s i+k) else 1

def colUp (x : Grid F) : Grid F
  | _, 0 => 1
  | i, j+1 => x i j
def rowUp (x : Grid F) : Grid F
  | (_, 0), _ => 1
  | (ν, r+1), j => x (ν,r) j
def rowDown (x : Grid F) : Grid F := fun i j => x (i.1,i.2+1) j

def Apart (x y : Grid F) : Prop := ∀ i j, x i j = 1 ∨ y i j = 1
def SameOff (m : Cut) (x y : Grid F) : Prop := ∀ i j, ¬m i j → x i j = y i j

lemma mask_split (m : Cut) (x : Grid F) : mask m x * mask (away m) x = x := by
  funext i j
  by_cases h : m i j <;> simp [mask,away,h]

lemma mask_apart {m n : Cut} (h : ∀ i j, m i j → ¬n i j) (x y : Grid F) :
    Apart (mask m x) (mask n y) := by
  intro i j
  by_cases a : m i j
  · exact Or.inr (ite_eq_right (h i j a))
  · exact Or.inl (ite_eq_right a)

lemma col_apart {p q : Row → Prop} (h : ∀ i, p i → ¬q i) (x y : Grid F) :
    Apart (mask (rows p) x) (colUp (mask (rows q) y)) := by
  intro i j
  cases j with
  | zero => exact Or.inr rfl
  | succ j =>
    by_cases a : p i
    · exact Or.inr (ite_eq_right (h i a))
    · exact Or.inl (ite_eq_right a)

lemma same_mask {m : Cut} {x y : Grid F} (h : SameOff m x y) :
    mask (away m) x = mask (away m) y := by
  funext i j
  by_cases a : m i j
  · simp [mask,away,a]
  · simp [mask,away,a,h i j a]

lemma mask_combine {p q : Row → Prop} (h : ∀ i, p i → ¬q i) (x : Grid F) :
    mask (rows (fun i => p i ∨ q i)) x = mask (rows p) x * mask (rows q) x := by
  funext i j
  by_cases a : p i
  · simp [mask, rows, a, h i a]
  · by_cases b : q i <;> simp [mask, rows, a, b]

lemma band_empty (s : Start) (x : Grid F) : mask (Band s 0) x = 1 := by
  funext i j
  simp [mask,Band]

lemma band_succ (s : Start) (k : ℕ) (x : Grid F) :
    mask (Band s (k+1)) x = mask (Band s k) x * mask (Slot s k) x := by
  funext i j
  by_cases e : j = s i+k
  · subst j
    simp [mask,Band,Slot,← Nat.add_assoc]
  · have z : (s i ≤ j ∧ j < s i + (k+1)) ↔ s i ≤ j ∧ j < s i+k := by omega
    have e' : ¬ Slot s k i j := e
    have z' : Band s (k+1) i j ↔ Band s k i j := z
    by_cases h : Band s k i j <;> simp [mask,e',z',h]

lemma apart_next (s : Start) (k : ℕ) (x y : Grid F) :
    Apart (mask (Band s k) x) (mask (Slot s k) y) :=
  mask_apart (fun _ _ h e => h.2.ne e) _ _

lemma pick_zero (s : Start) (x : Grid F) : pick s 0 x = mask (Slot s 0) x := by
  funext i j
  by_cases h : j = s i <;> simp [pick,mask,Slot,h]

lemma col_slot (s : Start) (k : ℕ) (x : Grid F) :
    colUp (mask (Slot s k) x) = mask (Slot s (k+1)) (colUp x) := by
  funext i j
  cases j with
  | zero => simp [colUp,mask,Slot]
  | succ j =>
    by_cases h : j = s i + k <;> simp [colUp,mask,Slot,← Nat.add_assoc,h]

lemma col_pick (s : Start) (n k : ℕ) (x : Grid F) :
    (colUp^[n]) (pick s k x) =
    fun i j => if j = s i + n then x i (s i+k) else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i j
    cases j <;> simp [colUp,← Nat.add_assoc]

lemma col_pick_self (s : Start) (k : ℕ) (x : Grid F) :
    (colUp^[k]) (pick s k x) = mask (Slot s k) x := by
  rw [col_pick]
  funext i j
  by_cases h : j = s i+k <;> simp [h,mask,Slot]

lemma mask_one (m : Cut) : mask m (1 : Grid F) = 1 := by
  funext i j
  simp [mask]

lemma comm_apply (a b : Grid F) (i : Row) (j : ℕ) :
    (⁅a,b⁆ : Grid F) i j = ⁅a i j,b i j⁆ := rfl

lemma mask_comm (m : Cut) (x y : Grid F) :
    mask m ⁅x,y⁆ = ⁅mask m x,mask m y⁆ := by
  funext i j
  by_cases h : m i j <;> simp [comm_apply,mask,h]

lemma pick_comm (s : Start) (k : ℕ) (x y : Grid F) :
    pick s k ⁅x,y⁆ = ⁅pick s k x,pick s k y⁆ := by
  funext i j
  by_cases h : j = s i <;> simp [comm_apply,pick,h]

lemma run_ones (n : ℕ) : run (fun _ => (1 : F)) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,ih,mul_one]

lemma run_add (f : ℕ → F) (s d : ℕ) :
    run f (s+d) = run f s * run (fun k => f (s+k)) d := by
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, run_succ, ih, run_succ (fun k => _), mul_assoc]

/-- Equality of a bounded subword gives equality of all partial products
strictly outside it, including the first column after it. -/
lemma run_equal_outside {f g : ℕ → F} {s d : ℕ}
    (hout : ∀ j, ¬(s ≤ j ∧ j < s+d) → f j = g j)
    (hblock : run (fun k => f (s+k)) d = run (fun k => g (s+k)) d)
    (j : ℕ) (hj : ¬(s ≤ j ∧ j < s+d)) : run f (j+1) = run g (j+1) := by
  by_cases a : j < s
  · exact run_congr (fun i hi => hout i (by omega))
  have h : run f (s+d) = run g (s+d) := by
    rw [run_add,run_add g,hblock,run_congr (f := f) (g := g) (n := s)
      (fun i hi => hout i (by omega))]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show s+d ≤ j+1 by omega)
  rw [hk,run_add,run_add g,h]
  exact congrArg (_ * ·) (run_congr (fun i _ => hout (s+d+i) (by omega)))

structure Table (F : Type) where
  a : Grid F
  b : Grid F

namespace Table

def c (w : Table F) := ⁅w.a,w.b⁆
def u (w : Table F) : Grid F := fun i j => run (w.c i) (j+1)
def select (w : Table F) (p : Row → Prop) : Table F :=
  ⟨mask (rows p) w.a, mask (rows p) w.b⟩
def rise (w : Table F) : Table F := ⟨rowUp w.a,rowUp w.b⟩
def next (w : Table F) : Table F := ⟨rowDown w.a,rowDown w.b⟩
def blank : Table F := ⟨1,1⟩

lemma recurrence (w : Table F) : colUp w.u * w.c = w.u := by
  funext i j
  cases j with
  | zero => simp [u,run_succ,colUp]
  | succ j => rfl

lemma u_select (w : Table F) (p : Row → Prop) : (w.select p).u = mask (rows p) w.u := by
  have e : (w.select p).c = mask (rows p) w.c := (mask_comm _ _ _).symm
  funext i j
  unfold u
  rw [e]
  unfold mask rows
  by_cases h : p i <;> simp [h,run_ones]

lemma u_rise (w : Table F) : w.rise.u = rowUp w.u := by
  funext ⟨ν,r⟩ j
  cases r with
  | zero =>
    have e : w.rise.c (ν,0) = fun _ => 1 := by
      funext k
      rw [c,comm_apply]
      exact commutatorElement_self (1 : F)
    rw [u,e,run_ones]
    rfl
  | succ r => rfl

lemma u_next (w : Table F) : w.next.u = rowDown w.u := rfl

lemma u_blank : (blank : Table F).u = 1 := by
  funext i j
  have e : (blank : Table F).c i = fun _ => 1 := by
    funext k
    exact commutatorElement_self (1 : F)
  rw [u,e,run_ones]
  rfl

lemma rise_next (w : Table F) : w.next.rise = w.select (fun i => i.2 ≠ 0) := by
  have h (x : Grid F) : rowUp (rowDown x) = mask (rows (fun i => i.2 ≠ 0)) x := by
    funext ⟨ν,r⟩ j
    cases r <;> simp [rowUp,rowDown,mask,rows]
  simp [rise,next,select,h]

end Table
end
end FiniteOrderTools.Summation
