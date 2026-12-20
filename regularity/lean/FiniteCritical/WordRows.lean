import FiniteCritical.WordCore

/-!
# Row and column expansions

In each column the combined input is u i * v i, in this order. Reducing
the permutation by two block swaps per column gives a linear bound on
the number of commutators. One identity pair keeps the count positive
even on an empty list of columns.
-/

namespace Critical.Word

open scoped commutatorElement

variable {G ι : Type*} [Group G]

/-- The small letters of one row of brackets. -/
def letters (xs : List ι) (A u : ι → G) : List G :=
  xs.flatMap fun i => [A i * u i * (A i)⁻¹, (u i)⁻¹]

/-- Expand a combined column, remembering the reversal under inversion. -/
def combined (xs : List ι) (A u v : ι → G) : List G :=
  xs.flatMap fun i =>
    [A i * u i * (A i)⁻¹, A i * v i * (A i)⁻¹, (v i)⁻¹, (u i)⁻¹]

theorem letters_prod (xs : List ι) (A u : ι → G) :
    (letters xs A u).prod = word xs A u := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change ([A i * u i * (A i)⁻¹, (u i)⁻¹] ++ letters xs A u).prod = _
    rw [List.prod_append, ih, word_cons]
    simp [commutatorElement_def]

theorem combined_prod (xs : List ι) (A u v : ι → G) :
    (combined xs A u v).prod = word xs A (fun i => u i * v i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change ([A i * u i * (A i)⁻¹, A i * v i * (A i)⁻¹, (v i)⁻¹, (u i)⁻¹] ++
      combined xs A u v).prod = _
    rw [List.prod_append, ih, word_cons]
    simp [commutatorElement_def, mul_assoc]

theorem letters_length (xs : List ι) (A u : ι → G) :
    (letters xs A u).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change ([_ , _] ++ letters xs A u).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem combined_perm (xs : List ι) (A u v : ι → G) :
    (combined xs A u v).Perm (letters xs A u ++ letters xs A v) := by
  unfold letters combined
  refine List.Perm.trans ?_ (List.flatMap_append_perm xs _ _).symm
  apply List.Perm.flatMap_left
  intro i _
  exact List.Perm.cons _ (List.perm_middle (l₁ := [_,_]) (l₂ := []))

theorem combined_length (xs : List ι) (A u v : ι → G) :
    (combined xs A u v).length = 4 * xs.length := by
  rw [(combined_perm xs A u v).length_eq, List.length_append, letters_length, letters_length]
  omega

/-- The correction for swapping neighboring letters, also valid for blocks. -/
theorem swap_ratio (L x y R : G) :
    (L*x*y*R)⁻¹ * (L*y*x*R) = R⁻¹ * ⁅y⁻¹,x⁻¹⁆ * R := by
  simp [commutatorElement_def, mul_assoc]

/-- Prefixes of corrections telescope in their actual order. -/
theorem telescope (p : ℕ → G) (n : ℕ) :
    ((List.range n).map fun i => (p i)⁻¹ * p (i+1)).prod = (p 0)⁻¹ * p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.prod_range_succ, ih]
    simp [mul_assoc]

/-- Two block swaps at a column. The tail already has its own correction. -/
private theorem error_step (a b c C W D : G) :
    ⁅C⁻¹*b*C,C⁻¹*⁅a,c⁆⁻¹*C⁆ *
      (⁅C⁻¹*⁅a,c⁆⁻¹*C,C⁻¹*W*C⁆ * (C⁻¹*W*D)) =
      (⁅a,b*c⁆*C)⁻¹ * (⁅a,b⁆*W) * (⁅a,c⁆*D) := by
  simp [commutatorElement_def, mul_assoc]

/-- Product correction for the row u and the remaining column tails v. -/
def errors : List ι → (ι → G) → (ι → G) → (ι → G) → List (G × G)
  | [], _, _, _ => [(1,1)]
  | i :: xs, A, u, v =>
    let C := word xs A (fun t => u t * v t)
    let W := word xs A u
    let T := ⁅A i,v i⁆
    (C⁻¹*u i*C, C⁻¹*T⁻¹*C) :: (C⁻¹*T⁻¹*C, C⁻¹*W*C) :: errors xs A u v

theorem errors_length (xs : List ι) (A u v : ι → G) :
    (errors xs A u v).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [errors, List.length_cons, ih]
    omega

theorem errors_eval (xs : List ι) (A u v : ι → G) :
    eval (errors xs A u v) =
      (word xs A (fun i => u i * v i))⁻¹ * word xs A u * word xs A v := by
  induction xs with
  | nil => simp [errors]
  | cons i xs ih =>
    simp only [errors, eval_cons, ih, word_cons]
    exact error_step _ _ _ _ _ _

/-- A finite telescope, with one correction per row. -/
theorem errors_telescope (xs : List ι) (A : ι → G) (u v : ℕ → ι → G)
    (h : ∀ k i, v k i = u k i * v (k+1) i) (n : ℕ) :
    ((List.range n).map fun k => eval (errors xs A (u k) (v (k+1)))).prod =
      (word xs A (v 0))⁻¹ * ((List.range n).map fun k => word xs A (u k)).prod *
        word xs A (v n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (fun i => u n i * v (n+1) i) = v n := funext fun i => (h n i).symm
    rw [List.prod_range_succ, List.prod_range_succ, ih, errors_eval, e]
    simp [mul_assoc]

end Critical.Word
