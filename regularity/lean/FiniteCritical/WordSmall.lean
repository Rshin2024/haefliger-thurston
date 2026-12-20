import FiniteCritical.WordBounds
import Mathlib.Algebra.Group.Conj

/-!
# Splitting a fixed-first bracket into four small-small brackets

Only one integer root of a displacer is needed for each word.
The displacer may itself depend on the integer. No real-parameter
one-parameter subgroup hypothesis is used.
-/

namespace Critical.Word

open scoped commutatorElement

variable {G ι : Type*} [Group G]

def orbit (a b : G) (j : ℕ) : G := a^j * b * (a^j)⁻¹

/-- The product starting at index zero and containing n entries. -/
def train (a b : G) (n : ℕ) : G := ((List.range n).map (orbit a b)).prod

/-- The product from index one to index n inclusive. -/
def tailTrain (a b : G) (n : ℕ) : G :=
  ((List.range n).map fun j => orbit a b (j+1)).prod

@[simp] theorem orbit_zero (a b : G) : orbit a b 0 = b := by simp [orbit]

theorem orbit_succ (a b : G) (j : ℕ) :
    orbit a b (j+1) = a * orbit a b j * a⁻¹ := by
  simp only [orbit, pow_succ', mul_inv_rev, mul_assoc]

theorem train_succ (a b : G) (n : ℕ) :
    train a b (n+1) = train a b n * orbit a b n :=
  List.prod_range_succ _ n

theorem train_first (a b : G) (n : ℕ) :
    train a b (n+1) = b * tailTrain a b n := by
  unfold train tailTrain
  rw [List.prod_range_succ',orbit_zero]

theorem tailTrain_succ (a b : G) (n : ℕ) :
    tailTrain a b (n+1) = tailTrain a b n * orbit a b (n+1) :=
  List.prod_range_succ (fun j => orbit a b (j+1)) n

theorem train_conj (a b : G) (n : ℕ) :
    a * train a b n * a⁻¹ = tailTrain a b n := by
  induction n with
  | zero => simp [train,tailTrain]
  | succ n ih =>
    rw [tailTrain_succ, train_succ, orbit_succ, ← ih]
    simp [mul_assoc]

theorem train_bracket (a b : G) (n : ℕ) :
    ⁅a,train a b (n+1)⁆ =
      tailTrain a b n * orbit a b (n+1) * (tailTrain a b n)⁻¹ * b⁻¹ := by
  rw [commutatorElement_def,train_conj,train_first,tailTrain_succ, mul_inv_rev, mul_assoc _ _ b⁻¹]

theorem power_split (a b : G) (n : ℕ) :
    ⁅a^(n+1),b⁆ =
      ⁅orbit a b (n+1),tailTrain a b n⁆ * ⁅a,train a b (n+1)⁆ := by
  rw [train_bracket]
  simp [commutatorElement_def,orbit,mul_assoc]

def powerPairs (a b : G) (n : ℕ) : List (G × G) :=
  [(orbit a b (n+1),tailTrain a b n),(a,train a b (n+1))]

theorem powerPairs_eval (a b : G) (n : ℕ) :
    eval (powerPairs a b n) = ⁅a^(n+1),b⁆ := by
  rw [power_split]
  simp [powerPairs]

theorem split_displaced (A T b : G) (h : Commute (T*A⁻¹*T⁻¹) b) :
    ⁅A,b⁆ = ⁅A*T*A⁻¹,T⁻¹*b*T⁆ * ⁅T⁻¹,b⁆ := by
  rw [displaced A b T h]
  simp [commutatorElement_def,mul_assoc]

def fourPairs (A T t b : G) (n : ℕ) : List (G × G) :=
  powerPairs (A*t*A⁻¹) (T⁻¹*b*T) n ++ powerPairs t⁻¹ b n

theorem fourPairs_eval (A T t b : G) (n : ℕ) (ht : t^(n+1) = T)
    (h : Commute (T*A⁻¹*T⁻¹) b) : eval (fourPairs A T t b n) = ⁅A,b⁆ := by
  rw [fourPairs,eval_append,powerPairs_eval,powerPairs_eval,conj_pow,inv_pow,ht]
  exact (split_displaced _ _ _ h).symm

def allPairs (xs : List ι) (A b : ι → G) (T t : G) (n : ℕ) : List (G × G) :=
  xs.flatMap fun i => fourPairs (A i) T t (b i) n

theorem allPairs_length (xs : List ι) (A b : ι → G) (T t : G) (n : ℕ) :
    (allPairs xs A b T t n).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (fourPairs (A i) T t (b i) n ++ allPairs xs A b T t n).length = _
    rw [List.length_append,ih,List.length_cons]
    have h : (fourPairs (A i) T t (b i) n).length = 4 := rfl
    omega

theorem allPairs_eval (xs : List ι) (A b : ι → G) (T t : G) (n : ℕ)
    (ht : t^(n+1) = T) (h : ∀ i ∈ xs, Commute (T*(A i)⁻¹*T⁻¹) (b i)) :
    eval (allPairs xs A b T t n) = word xs A b := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    change eval (fourPairs (A i) T t (b i) n ++ allPairs xs A b T t n) = _
    rw [eval_append,ih h.2,word_cons,fourPairs_eval _ _ _ _ _ ht h.1]

/-- For the first factor the same orbit is traversed backwards, followed
by conjugation by the original actor. This avoids any analytic estimate
for a full power on the complement of the support. -/
theorem first_orbit (A T t b : G) {j m : ℕ} (hj : j ≤ m) (ht : t^m = T)
    (h : Commute (T*A⁻¹*T⁻¹) b) :
    orbit (A*t*A⁻¹) (T⁻¹*b*T) j = A * orbit t⁻¹ b (m-j) * A⁻¹ := by
  have c : A⁻¹ * (T⁻¹*b*T) * A = T⁻¹*b*T := by
    calc
      _ = T⁻¹ * ((T*A⁻¹*T⁻¹)*b) * T * A := by simp [mul_assoc]
      _ = _ := by rw [h.eq]; simp [mul_assoc]
  have hT : T = t^(m-j)*t^j := by rw [← pow_add, Nat.sub_add_cancel hj, ht]
  have e : t^j*T⁻¹ = (t⁻¹)^(m-j) := by rw [hT,inv_pow]; simp
  calc
    _ = A * (t^j * (A⁻¹ * (T⁻¹*b*T) * A) * (t^j)⁻¹) * A⁻¹ := by
      rw [orbit,conj_pow]
      simp [mul_assoc]
    _ = A * ((t^j*T⁻¹) * b * (t^j*T⁻¹)⁻¹) * A⁻¹ := by
      rw [c]
      simp [mul_assoc]
    _ = _ := by rw [e,orbit]

variable {P Q : G → Prop} {a b : G} {n : ℕ}

theorem train_short (h : ∀ j ≤ n, P (orbit a b j)) :
    Short P n (train a b n) := by
  have hh := Short.prod ((List.range n).map (orbit a b)) (P := P) (by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact h j (List.mem_range.mp hj).le)
  simpa only [train,List.length_map,List.length_range] using hh

theorem tailTrain_short (h : ∀ j ≤ n+1, P (orbit a b j)) :
    Short P n (tailTrain a b n) := by
  have hh := Short.prod ((List.range n).map fun j => orbit a b (j+1)) (P := P) (by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact h (j+1) (Nat.succ_le_succ (List.mem_range.mp hj).le))
  simpa only [tailTrain,List.length_map,List.length_range] using hh

/-- The entries are either a single small root or at most n+1
consecutive orbit elements, including the last singleton. -/
theorem powerPairs_bound (ha : Q a) (h : ∀ j ≤ n+1, P (orbit a b j))
    (bound : ∀ x, Short P (n+1) x → Q x) :
    ∀ p ∈ powerPairs a b n, Q p.1 ∧ Q p.2 := by
  intro p hp
  simp only [powerPairs,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨bound _ ((Short.of (h _ le_rfl)).weaken (by omega)),
      bound _ ((tailTrain_short h).weaken (by omega))⟩
  · exact ⟨ha,bound _ (train_short h)⟩

end Critical.Word
