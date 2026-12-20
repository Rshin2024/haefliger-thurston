import TransportCore.AssemblyLanes
import TransportCore.AssemblyTrace

/-!
# A separated three-phase address routing

Both short end sweeps are oriented from an integer address to its
lane. The second is used backwards at the level of equality. Thus
three translation types suffice over all phases together.
-/

namespace FiniteOrderTools.Assembly.Address
noncomputable section
open Real

variable {I : Type}

def clearance (q : ℕ) : ℝ := min (width q) (1/(5*((count q : ℝ)+1)))

lemma clearance_pos (q : ℕ) : 0 < clearance q := lt_min (width_pos q) (by positivity)

lemma clearance_small (q : ℕ) : clearance q ≤ 1 := by
  apply le_trans (min_le_right _ _)
  rw [div_le_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (count q) : (0:ℝ) ≤ count q)]

lemma clearance_bound (q : ℕ) :
    1/(5*(10*(budget q : ℝ)*budget q+1)) ≤ clearance q := by
  apply le_min
  · apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (budget_pos q))
    have b : (1:ℝ) ≤ budget q := by exact_mod_cast budget_pos q
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    have e : (count q : ℝ) ≤ 10*(budget q : ℝ)*budget q := by exact_mod_cast count_bound q
    linarith

def Separated (a : I → ℕ) : Prop :=
  ∀ i j, i ≠ j → a i + 10 ≤ a j ∨ a j + 10 ≤ a i

structure Addresses (I : Type) where
  old : I → ℕ
  new : I → ℕ
  fromSep : Separated old
  toSep : Separated new

def distance (q r : ℕ) := (q-r) + (r-q)

def along (q r k : ℕ) := if q ≤ r then q+k else q-k

lemma travel (q r : ℕ) : along q r (distance q r) = r := by
  unfold along distance
  split <;> omega

lemma no_repeat {q r j k : ℕ} (hj : j ≤ distance q r) (hk : k ≤ distance q r)
    (e : along q r j = along q r k) : j = k := by
  unfold along at e
  unfold distance at *
  split at e <;> omega

lemma travel_step {q r j : ℕ} (h : j < distance q r) :
    (along q r (j+1) : ℝ) - (along q r j : ℝ) = 1 ∨
    (along q r (j+1) : ℝ) - (along q r j : ℝ) = -1 := by
  have e : along q r (j+1) = along q r j + 1 ∨ along q r j = along q r (j+1) + 1 := by
    unfold distance at h
    unfold along
    split <;> omega
  rcases e with e | e
  · left; rw [e]; push_cast; ring
  · right; rw [e]; push_cast; ring

def Allowed (x : ℝ) : Prop := x = √2-1 ∨ x = 1 ∨ x = -1

/-- Each phase records a simultaneous set of disjoint charts, with
size, steps and clearance controlled by the two endpoint addresses. -/
structure Phase (a : Addresses I) where
  len : I → ℕ
  pos : I → ℕ → ℝ
  length : ∀ i, len i ≤ 10*budget (a.old i)*budget (a.old i) + a.old i + a.new i
  bounded : ∀ i j, j ≤ len i → 0 ≤ pos i j ∧ pos i j ≤ (a.old i : ℝ) + a.new i + 2
  legal : ∀ i j, j < len i → Allowed (pos i (j+1) - pos i j)
  spaced : ∀ i j k l, k ≤ len i → l ≤ len j → (i,k) ≠ (j,l) →
    clearance (a.old i) ≤ |pos i k - pos j l|

namespace Addresses

variable (a : Addresses I)

/-- The one construction applies at either end of the route. -/
def endPhase (b : I → ℕ) (s : Separated b) (bound : ∀ i, b i ≤ a.old i + a.new i) :
    Phase a where
  len i := count (a.old i)
  pos i j := b i + walk j
  length i := (count_bound _).trans (by omega)
  bounded i j _ := by
    have h : (b i : ℝ) ≤ (a.old i : ℝ) + a.new i := by exact_mod_cast bound i
    exact ⟨add_nonneg (Nat.cast_nonneg _) (walk_bound _).1,by linarith [(walk_bound j).2,root.2]⟩
  legal _ j _ := by
    rw [add_sub_add_left_eq_sub]
    exact (walk_step j).imp id Or.inr
  spaced i j k l hk hl ne := by
    by_cases e : i = j
    · subst j
      rw [add_sub_add_left_eq_sub]
      exact (min_le_right _ _).trans (walk_gap hk hl (by rintro rfl; exact ne rfl))
    apply (clearance_small _).trans
    rcases s i j e with ij|ji
    · have c : (b i : ℝ) + 10 ≤ (b j : ℝ) := by exact_mod_cast ij
      apply le_trans _ (neg_le_abs _)
      linarith [(walk_bound k).2,(walk_bound l).1,root.2]
    · have c : (b j : ℝ) + 10 ≤ (b i : ℝ) := by exact_mod_cast ji
      apply le_trans _ (le_abs_self _)
      linarith [(walk_bound l).2,(walk_bound k).1,root.2]

def enter : Phase a := a.endPhase a.old a.fromSep fun _ => Nat.le_add_right _ _

def leave : Phase a := a.endPhase a.new a.toSep fun _ => Nat.le_add_left _ _

def middle : Phase a where
  len i := distance (a.old i) (a.new i)
  pos i j := (along (a.old i) (a.new i) j : ℝ) + lane (a.old i)
  length _ := by unfold distance; omega
  bounded i j hj := by
    refine ⟨add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _),?_⟩
    have e : along (a.old i) (a.new i) j ≤ a.old i + a.new i := by
      unfold distance at hj
      unfold along
      split <;> omega
    have b : (along (a.old i) (a.new i) j : ℝ) ≤ (a.old i : ℝ) + a.new i := by
      exact_mod_cast e
    linarith [(margin (a.old i)).2,width_pos (a.old i)]
  legal _ _ h := by rw [add_sub_add_right_eq_sub]; exact Or.inr (travel_step h)
  spaced i j k l hk hl ne := by
    apply le_trans (min_le_left _ _)
    apply apart
    by_cases e : i = j
    · subst j
      exact Or.inr fun h => ne (by rw [no_repeat hk hl h])
    · exact Or.inl (by have b := a.fromSep i j e; omega)

lemma from_old (i : I) : a.enter.pos i 0 = a.old i := by simp [enter,endPhase]

lemma to_new (i : I) : a.leave.pos i 0 = a.new i := by simp [leave,endPhase]

lemma join_in (i : I) : a.enter.pos i (a.enter.len i) = a.middle.pos i 0 := by
  simp [enter,endPhase,middle,along]

lemma join_out (i : I) : a.leave.pos i (a.leave.len i) = a.middle.pos i (a.middle.len i) := by
  simp [leave,endPhase,middle,travel]

end Addresses

namespace Phase

variable {a : Addresses I} (R : Phase a)

def delta (u : I × ℕ) := R.pos u.1 (u.2+1) - R.pos u.1 u.2

def color (u : I × ℕ) : Fin 3 := by
  classical
  exact if R.delta u = √2-1 then 0 else if R.delta u = 1 then 1 else 2

def translation (k : Fin 3) : ℝ := if k = 0 then √2-1 else if k = 1 then 1 else -1

lemma one_move (u : I × ℕ) (h : u.2 < R.len u.1) :
    R.delta u = translation (R.color u) := by
  classical
  have e : Allowed (R.delta u) := R.legal _ _ h
  by_cases a : R.delta u = √2-1
  · simp [color,translation,a]
  by_cases b : R.delta u = 1
  · simp only [color,ite_eq_right a,ite_eq_left b]
    simpa [translation] using b
  · simp only [color,ite_eq_right a,ite_eq_right b]
    simpa [translation] using ((e.resolve_left a).resolve_left b)

theorem same_move {u v : I × ℕ} (hu : u.2 < R.len u.1) (hv : v.2 < R.len v.1)
    (h : R.color u = R.color v) : R.delta u = R.delta v := by
  rw [R.one_move u hu,R.one_move v hv,h]

end Phase

end
end FiniteOrderTools.Assembly.Address
