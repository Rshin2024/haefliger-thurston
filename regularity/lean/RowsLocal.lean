import HopfRule

/-! Pointwise local transitions and the entries of a padded word. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open scoped commutatorElement
variable {G : Type} [Group G]

def blank (G : Type) [Group G] : G × G := (1,1)
def zeros (G : Type) [Group G] (n : ℕ) : Word G := List.replicate n (blank G)
lemma zero_count (G : Type) [Group G] (n : ℕ) : (zeros G n).length = n := List.length_replicate

lemma cat_left (p q : Word G) {j : ℕ} (hj : j < p.length) :
    entry (p++q) j = entry p j := by rw [entry,List.getElem?_append_left hj];rfl

lemma cat_right (p q : Word G) (j : ℕ) : entry (p++q) (p.length+j) = entry q j := by
  rw [entry,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

lemma cat_cut (p q : Word G) {j : ℕ} (hj : p.length ≤ j) :
    entry (p++q) j = entry q (j-p.length) := by
  rw [entry,List.getElem?_append_right hj]
  rfl

lemma zeros_entry (n k : ℕ) : entry (zeros G n) k = blank G := by
  by_cases h : k < n
  · have hx : k < (zeros G n).length := by simpa only [zero_count] using h
    rw [entry,List.getElem?_eq_getElem hx];simp [zeros]
  exact entry_beyond _ _ (by rw [zero_count];omega)

lemma pad_entry (q : Word G) (n k : ℕ) : entry (q ++ zeros G n) k = entry q k := by
  by_cases h : k < q.length
  · exact cat_left _ _ h
  rw [cat_cut q _ (le_of_not_gt h),zeros_entry,entry_beyond q k (le_of_not_gt h)]
  rfl

def waitRule : Rule where
  Alphabet := Unit
  before := []
  after := []
  law := rfl

def swap : Rule where
  Alphabet := Bool
  before := [(FreeGroup.of true, FreeGroup.of false),(1,1)]
  after := [(1,1),(FreeGroup.of true, FreeGroup.of false)]
  law := by simp [val]

def back (r : Rule) : Rule where
  Alphabet := r.Alphabet
  before := r.after
  after := r.before
  law := r.law.symm

def extra (R : List Rule) := waitRule :: swap :: back swap :: R

def Step (R : List Rule) (A : G → Prop) (u v : Word G) :=
  val u = val v ∧ ∃ r ∈ extra R, ∃ s : ℕ, s ≤ u.length + v.length ∧ ∃ z : r.Alphabet → G,
    (∀ x, A (z x)) ∧
    (∀ k < r.width, entry u (s+k) = instantiate r.before z k) ∧
    (∀ k < r.width, entry v (s+k) = instantiate r.after z k) ∧
    ∀ j, ¬(s ≤ j ∧ j < s+r.width) → entry u j = entry v j

variable {A : G → Prop} {R : List Rule} {u v : Word G} {r : Rule}

lemma keep (a : A 1) (e : ∀ j, entry u j = entry v j) : Step R A u v := by
  refine ⟨?_,?_⟩
  · let n := max u.length v.length
    rw [←val_padded u n (le_max_left _ _),←val_padded v n (le_max_right _ _)]
    exact run_congr fun i _ => by rw [e]
  refine ⟨waitRule,by simp [extra],0,Nat.zero_le _,fun _ => 1,fun _ => a,?_,?_,fun j _ => e j⟩
  · intro k h;exact False.elim (Nat.not_lt_zero k h)
  · intro k h;exact False.elim (Nat.not_lt_zero k h)

lemma Step.refl (a : A 1) (u : Word G) : Step R A u u := keep a (fun _ => rfl)

lemma swap_uses {x y : G} (a : A x) (b : A y) :
    Uses swap A [(x,y),blank G] [blank G,(x,y)] := by
  let z : Bool → G := fun t => if t then x else y
  refine ⟨z,?_,?_,?_⟩
  · intro i
    change Bool at i
    cases i
    · exact b
    · exact a
  · simp only [onWord,swap,blank,List.map_cons,List.map_nil]
    erw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,map_one (FreeGroup.lift z)];rfl
  · simp only [onWord,swap,blank,List.map_cons,List.map_nil]
    erw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,map_one (FreeGroup.lift z)];rfl

lemma reverse_use (h : Uses r A u v) : Uses (back r) A v u := by
  obtain ⟨z,hz,l,k⟩ := h
  exact ⟨z,hz,k,l⟩

lemma val_zeros (n : ℕ) : val (zeros G n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change val (blank G :: zeros G n) = _
    rw [val,ih]
    simp [blank]

theorem local_step (hr : r ∈ extra R) (h : Uses r A u v)
    (p q : Word G) {a b : ℕ}
    (l : u.length + a = r.width) (k : v.length + b = r.width) :
    Step R A (p ++ (u ++ zeros G a) ++ q) (p ++ (v ++ zeros G b) ++ q) := by
  have hu : (u ++ zeros G a).length = r.width := by rw [List.length_append,zero_count,l]
  have hv : (v ++ zeros G b).length = r.width := by rw [List.length_append,zero_count,k]
  obtain ⟨z,hz,e,f⟩ := h.slots
  refine ⟨by simp only [val_append,val_zeros,h.equal],?_⟩
  refine ⟨r,hr,p.length,by simp only [List.length_append];omega,z,hz,?_,?_,?_⟩
  · intro j hj
    rw [List.append_assoc,cat_right,cat_left _ _ (by omega),pad_entry,e]
  · intro j hj
    rw [List.append_assoc,cat_right,cat_left _ _ (by omega),pad_entry,f]
  · intro j hj
    by_cases h' : j < p.length
    · rw [List.append_assoc,cat_left _ _ h',List.append_assoc,cat_left _ _ h']
    · have tu : (p ++ (u ++ zeros G a)).length ≤ j := by
        rw [List.length_append,hu];omega
      have tv : (p ++ (v ++ zeros G b)).length ≤ j := by
        rw [List.length_append,hv];omega
      rw [cat_cut _ _ tu,cat_cut _ _ tv,List.length_append,hu,List.length_append,hv]

end HaefligerThurston.Rows
