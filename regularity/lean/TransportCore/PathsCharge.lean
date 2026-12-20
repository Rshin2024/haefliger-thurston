import TransportCore.PathsPaid

/-!
# Total width and vertex incidence in one budget

The empty probe counts all signed occurrences. A vertex probe
charges once for each tuple in which that vertex appears, whether
or not it appears at more than one index.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Refinement Refinement.Tuples
open scoped Classical

abbrev Budget (X : Type) := Option X → ℕ

def allot {X : Type} (W D : ℕ) : Budget X
  | none => W
  | some _ => D

def ticket {X : Type} (P : X → Prop) : Budget X
  | none => 1
  | some x => if P x then 1 else 0

def charge {X : Type} (l : List X) : Budget X := ticket (· ∈ l)
abbrev ListCost {X : Type} (P : List X → Prop) := Paid word P (@charge X)

variable {X Y T U A B : Type} [AddCommGroup A] [AddCommGroup B]

@[simp] lemma allot_width (w d : ℕ) : (allot w d : Budget X) none = w := rfl
@[simp] lemma allot_fee (w d : ℕ) (x : X) : allot w d (some x) = d := rfl

@[simp] lemma ticket_width (P : X → Prop) : ticket P none = 1 := rfl
lemma ticket_fee (P : X → Prop) (x : X) : ticket P (some x) = if P x then 1 else 0 := rfl

lemma ticket_add (a b c d : ℕ) :
    (allot a b : Budget X) + allot c d = allot (a+c) (b+d) := by funext i;cases i <;> rfl

lemma allot_le {a b c d : ℕ} (h : a ≤ c) (k : b ≤ d) : (allot a b : Budget X) ≤ allot c d := by
  intro i;cases i
  · exact h
  · exact k

lemma ticket_bounded (P : X → Prop) : ticket P ≤ allot 1 1 := by
  intro i;cases i with
  | none => exact le_rfl
  | some x => rw [ticket_fee,allot_fee];split; exact le_rfl;exact Nat.zero_le _

lemma ticket_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : ticket P ≤ ticket Q := by
  intro i;cases i with
  | none => exact le_rfl
  | some x =>
    rw [ticket_fee,ticket_fee]
    split
    · rename_i e;rw [ite_eq_left (h _ e)]
    · exact Nat.zero_le _

/-- A new vertex sees at most D copies per occurrence at its listed old vertices. -/
def rate (W D : ℕ) (see : Y → Finset X) : Budget X →+ Budget Y where
  toFun r := fun k => match k with
    | none => W*r none
    | some y => D*∑ x ∈ see y, r (some x)
  map_zero' := by funext k;cases k <;> simp
  map_add' := by intros;funext k;cases k <;> simp [mul_add,Finset.sum_add_distrib]

@[simp] lemma rate_width (W D : ℕ) (see : Y → Finset X) (r : Budget X) :
    rate W D see r none = W*r none := rfl
lemma rate_fee (W D : ℕ) (see : Y → Finset X) (r : Budget X) (y : Y) :
    rate W D see r (some y) = D*∑ x ∈ see y, r (some x) := rfl

lemma rate_one (W D : ℕ) (see : Y → X) (r : Budget X) (y : Y) :
    rate W D (fun y => {see y}) r (some y) = D*r (some (see y)) := by
  rw [rate_fee,Finset.sum_singleton]

lemma rate_bound {m : ℕ} (W D : ℕ) (see : Y → Finset X) (a b : ℕ)
    (l : ∀ y, (see y).card ≤ m) :
    rate W D see (allot a b) ≤ allot (W*a) (D*(m*b)) := by
  intro y
  cases y with
  | none => exact le_rfl
  | some y =>
    rw [rate_fee,allot_fee]
    simp only [allot_fee,Finset.sum_const,smul_eq_mul]
    gcongr
    exact l y

lemma rate_point {W D : ℕ} {see : Y → Finset X} {P : X → Prop} {y : Y}
    (h : ∃ x ∈ see y, P x) : D ≤ rate W D see (ticket P) (some y) := by
  obtain ⟨x,hx,p⟩ := h
  have a := Finset.single_le_sum (f:=fun x => ticket P (some x)) (fun _ _ => Nat.zero_le _) hx
  rw [rate_fee]
  have : 1 ≤ ∑ x ∈ see y, ticket P (some x) := by
    exact le_trans (by rw [ticket_fee,ite_eq_left p]) a
  exact (Nat.mul_one D).symm.le.trans (Nat.mul_le_mul_left D this)

lemma rate_test {W D : ℕ} {P : X → Prop} {see : Y → Finset X} {r : Budget Y}
    (w : r none ≤ W) (i : ∀ y, r (some y) ≤ D)
    (s : ∀ y, r (some y) ≠ 0 → ∃ x ∈ see y, P x) :
    r ≤ rate W D see (ticket P) := by
  intro y
  cases y with
  | none => rwa [rate_width,ticket_width,mul_one]
  | some y =>
    by_cases b : r (some y) = 0
    · rw [b];exact Nat.zero_le _
    exact (i y).trans (rate_point (s _ b))

namespace Paid
variable {g : T → A} {g' : U → B} {P : T → Prop} {Q : U → Prop}
  {f : T → Budget X} {f' : U → Budget Y} {a : A} {m d : ℕ}

lemma transfer (e : Paid g P f (allot m d) a) (u : A →+ B) (W D L : ℕ)
    (see : Y → Finset X) (b : ∀ y, (see y).card ≤ L)
    (h : ∀ t, P t → Paid g' Q f' (rate W D see (f t)) (u (g t))) :
    Paid g' Q f' (allot (W*m) (D*(L*d))) (u a) :=
  (e.map u (rate W D see) h).raise (rate_bound _ _ _ _ _ b)

lemma shift (e : Paid g P f (allot m d) a) (u : A →+ B) (W D : ℕ) (see : Y → X)
    (h : ∀ t, P t → Paid g' Q f' (rate W D (fun y => {see y}) (f t)) (u (g t))) :
    Paid g' Q f' (allot (W*m) (D*d)) (u a) := by
  simpa only [one_mul] using e.transfer u W D 1 (fun y => {see y}) (by simp) h

end Paid
end FiniteOrderTools.Paths
