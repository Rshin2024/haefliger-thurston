import TransportCore.PathsCubeStackCost

/-!
# A polynomial bounded-incidence filling of one ordered cycle

The original positions embed in the all-zero corner of the grid.
The bound at each such position is proportional to its own incoming
incidence. At fresh positions the bound is uniform in the box size
and total width.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Classical

variable {n M B D w : ℕ} {u : Grid n ℤ} {z : Raw ℕ}

lemma stack_price (e : u ∈ Box n n M ℤ) (h : ∀ c, (u c).natAbs ≤ B)
    (r : ∀ c, (diff 0 n u c).natAbs ≤ D) (a : 0 < n) :
    ListCost (Arity (n+1)) (stackBudget n M B D) (stack center tag B u) := by
  refine (Paid.sum (heights B) (fun t _ => cap_cost e a t)).raise ?_
  intro q
  rw [Finset.sum_comm,Finset.sum_apply]
  simp only [Finset.sum_apply]
  cases q with
  | none =>
    rw [stackBudget,stackW]
    calc
      _ ≤ ∑ _ ∈ cells n M, (2*B*topFactor n+D*sideFactor n) := by
        apply Finset.sum_le_sum
        intro c _
        simp only [Pi.add_apply,Finset.sum_add_distrib]
        exact Nat.add_le_add (top_width _ _ _) (side_max e h r _ _)
      _ ≤ _ := by
        rw [Finset.sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (cells_count n M)
  | some v =>
    rw [stackBudget]
    split
    · refine sum_ticket (topFactor n + D*sideFactor n) _ v.1 _ _ ?_ ?_ le_rfl
      · intro c
        simp only [Pi.add_apply,Finset.sum_add_distrib]
        exact Nat.add_le_add (top_local _ _ _ _) (side_max e h r _ _)
      · intro c hc
        exact Finset.sum_eq_zero fun t _ => no_charge u c t _ (fun s => hc s.1)
    rename_i w
    exact le_of_eq (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun t _ =>
      no_charge u c t _ (fun s => w s.2))

def put (n : ℕ) : ℕ → Node Label := send old ∘ origin (n+1)

def filling (n M w : ℕ) (z : Raw ℕ) := fill id center old tag n (bulk n M w) z

def invoice (n M : ℕ) : Budget ℕ →+ Budget (Node Label) :=
  rate (compareW (n+1) M) (compareD (n+1)) (see (n+1))

def totalCost (n M w D : ℕ) (r : Budget ℕ) :=
  invoice n M r + stackBudget (n+1) M (bulk n M w) (localCost n D)

lemma filling_price {b : Budget ℕ} (e : ListCost (Source n M) b z) (v : b ≤ allot w D)
    (a : boundary ℕ z = 0) :
    ListCost (Arity (n+2)) (totalCost n M w D b) (filling n M w z) := by
  have g := e.raise v
  have m : aug ℕ z = 0 := by rw [aug_val,a,map_zero]
  have o : ordinary ℕ z = 0 := by rw [ordinary_val,m,zero_smul,sub_zero,a]
  have h := projection_box g
  have d := drag_fills h ((mass_collapse id _ _).trans m) (by rw [collapse_chain,o,map_zero])
  have r : ∀ c, (diff 0 (n+1) (drag (collapse id (n+1) z)) c).natAbs ≤ localCost n D := by
    intro c;rw [d];exact projection_local g _
  exact (e.map (compare id center old (n+1)) (invoice n M)
    (fun _ h => compare_price h)).add
      (stack_price (box_drag h) (projection_bulk g) r (Nat.succ_pos _))

lemma arity_boundary {k : ℕ} {b : Budget (Node Label)} {z : Raw (Node Label)}
    (e : ListCost (Arity (k+2)) b z) : ordinary _ z = boundary _ z := by
  rw [ordinary_val]
  have v : aug _ z = 0 := by
    apply AddMonoidHom.mem_ker.mp
    apply e.mem
    intro l h
    change l.length=k+2 at h
    rcases l with _|⟨x,_|⟨y,xs⟩⟩
    · simp at h
    · simp at h
    exact AddMonoidHom.mem_ker.mpr (aug_higher _ _ _)
  rw [v,zero_smul,sub_zero]

theorem filling_eq (e : ListCost (Source n M) (allot w D) z) (a : boundary ℕ z = 0) :
    boundary _ (filling n M w z) = reindex (put n) z := by
  rw [← arity_boundary (filling_price e (le_refl _) a)]
  exact fill_boundary id center old tag (no_empty e) a (projection_box e) (projection_bulk e)

def width (n M w D : ℕ) :=
  compareW (n+1) M * w + stackW (n+1) M (bulk n M w) (localCost n D)
def incidence (n D : ℕ) :=
  compareD (n+1)*((n+1)*D) + stackD (n+1) (localCost n D)

lemma total_bound {b : Budget ℕ} (n M : ℕ) (v : b ≤ allot w D) :
    totalCost n M w D b ≤ allot (width n M w D) (incidence n D) := by
  have h : invoice n M b ≤
      allot (compareW (n+1) M*w) (compareD (n+1)*((n+1)*D)) :=
    (charge_mono _ v).trans (rate_bound _ _ _ _ _ (see_size n))
  have s : stackBudget (n+1) M (bulk n M w) (localCost n D) ≤
      allot (stackW (n+1) M (bulk n M w) (localCost n D)) (stackD (n+1) (localCost n D)) := by
    intro i
    cases i with
    | none => exact le_rfl
    | some y =>
      rw [stackBudget,allot_fee]
      split
      · exact le_rfl
      exact Nat.zero_le _
  unfold totalCost width incidence
  rw [← ticket_add]
  exact fun i => Nat.add_le_add (h i) (s i)

lemma total_old (n M w D : ℕ) (b : Budget ℕ) (i : ℕ) :
    totalCost n M w D b (some (put n i)) = compareD (n+1)*b (some i) := by
  have e : ¬Fresh (put n i) := by simp [Fresh,put,send,old]
  rw [totalCost,Pi.add_apply,stackBudget,ite_eq_right e,add_zero,invoice,rate_fee,
    show see (n+1) (put n i)={i} by rfl,Finset.sum_singleton]

theorem one_cycle (e : ListCost (Source n M) (allot w D) z) (a : boundary ℕ z = 0) :
    ∃ y : Raw (Node Label), boundary _ y = reindex (put n) z ∧
      ListCost (Arity (n+2)) (allot (width n M w D) (incidence n D)) y :=
  ⟨_,filling_eq e a,(filling_price e (le_refl _) a).raise (total_bound _ _ (le_refl _))⟩

end FiniteOrderTools.Paths.Cube
