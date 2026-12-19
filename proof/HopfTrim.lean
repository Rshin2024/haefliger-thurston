import HopfDynkin

/-!
# Bounded Lie terms during the BCH computation

Every intermediate list can be kept below the word-length cutoff.
We also combine repeated monomials and discard zero coefficients and
self-brackets. These reductions are proved to preserve both the group
identity and the degree-two coefficient.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Dynkin
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℚ A] {x y : A} {n : ℕ}

deriving instance DecidableEq for Term

lemma depth_size (x y : A) (u : Term) : u.eval x y ∈ depth x y (size u) := by
  induction u with
  | first => exact left_mem _ _
  | second => exact right_mem _ _
  | bracket u v hu hv => exact depth_lie hu hv

def keep (n : ℕ) (t : ℚ × Term × Term) :=
  t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2 ∧ size (.bracket t.2.1 t.2.2) < n

instance (n : ℕ) (t : ℚ × Term × Term) : Decidable (keep n t) := by unfold keep; infer_instance

def insertTerm (q : ℚ) (u v : Term) : Terms → Terms
  | [] => [(q,u,v)]
  | (c,p,r)::ts => if (p,r) = (u,v) then (q+c,u,v)::ts else (c,p,r)::insertTerm q u v ts

def combine : Terms → Terms
  | [] => []
  | (q,u,v)::ts => insertTerm q u v (combine ts)

def trimmed (n : ℕ) (ts : Terms) :=
  (combine (ts.filter (fun t => decide (keep n t)))).filter (fun t => decide (keep n t))

def Sparse (n : ℕ) (ts : Terms) : Prop :=
  (ts.map Prod.snd).Nodup ∧ ∀ t ∈ ts, keep n t

lemma insert_preserves {s : Terms} (q : ℚ) (u v : Term) :
    ∀ p ∈ (insertTerm q u v s).map Prod.snd, p = (u,v) ∨ p ∈ s.map Prod.snd := by
  induction s with
  | nil => simp [insertTerm]
  | cons a s ih =>
    obtain ⟨r,l,t⟩ := a
    rw [insertTerm]
    split
    · intro p hp
      rcases List.mem_cons.mp hp with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro p hp
      rcases List.mem_cons.mp hp with h|h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      · exact (ih p h).imp_right (List.mem_cons_of_mem _)

lemma insert_nodup (q : ℚ) (u v : Term) {s : Terms} (h : (s.map Prod.snd).Nodup) :
    ((insertTerm q u v s).map Prod.snd).Nodup := by
  induction s with
  | nil => simp [insertTerm]
  | cons a s ih =>
    obtain ⟨r,l,t⟩ := a
    rw [List.map_cons,List.nodup_cons] at h
    rw [insertTerm]
    split
    · rename_i e
      rw [List.map_cons,List.nodup_cons]
      exact ⟨by rw [show ((q,u,v).2) = (l,t) from e.symm]; exact h.1,h.2⟩
    · rename_i e
      rw [List.map_cons,List.nodup_cons]
      exact ⟨fun a => (insert_preserves q u v _ a).elim e h.1,ih h.2⟩

lemma combine_nodup (s : Terms) : ((combine s).map Prod.snd).Nodup := by
  induction s with
  | nil => simp [combine]
  | cons a s ih =>
    obtain ⟨q,u,v⟩ := a
    exact insert_nodup q u v ih

lemma sparse_trimmed (n : ℕ) (s : Terms) : Sparse n (trimmed n s) := by
  refine ⟨(combine_nodup _).sublist (List.filter_sublist.map Prod.snd),?_⟩
  intro t ht
  exact of_decide_eq_true (List.mem_filter.mp ht).2

lemma correction_insert (x y : A) (q : ℚ) (u v : Term) (s : Terms) :
    correction x y (insertTerm q u v s) = q • ⁅u.eval x y,v.eval x y⁆ + correction x y s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨r,l,t⟩ := a
    rw [insertTerm]
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [correction,correction,add_smul,add_assoc]
    · rw [correction,correction,ih,add_left_comm]

lemma correction_combine (x y : A) (s : Terms) :
    correction x y (combine s) = correction x y s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨q,u,v⟩ := a
    rw [combine,correction_insert,ih,correction]

lemma quad_insert (q : ℚ) (u v : Term) (s : Terms) :
    quadratic (insertTerm q u v s) = q * quadraticPair u v + quadratic s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨r,l,t⟩ := a
    rw [insertTerm]
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [quadratic,quadratic,add_mul,add_assoc]
    · rw [quadratic,quadratic,ih,add_left_comm]

lemma quad_combine (s : Terms) : quadratic (combine s) = quadratic s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨q,u,v⟩ := a
    rw [combine,quad_insert,ih,quadratic]

lemma omitted (q : ℚ) (u v : Term) (h : ¬ keep n (q,u,v)) :
    q = 0 ∨ u = v ∨ n ≤ size (.bracket u v) := by
  by_cases a : q = 0
  · exact Or.inl a
  by_cases b : u = v
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (le_of_not_gt (fun e => h ⟨a,b,e⟩)))

lemma quad_trim (hn : 2 < n) (ts : Terms) : quadratic (trimmed n ts) = quadratic ts := by
  have aux (s : Terms) :
      quadratic (s.filter (fun t => decide (keep n t))) = quadratic s := by
    induction s with
    | nil => rfl
    | cons t s ih =>
      obtain ⟨q,u,v⟩ := t
      by_cases h : keep n (q,u,v)
      · rw [List.filter_cons_of_pos (by simpa using h),quadratic,quadratic,ih]
      · rw [List.filter_cons_of_neg (by simpa using h),ih,quadratic]
        rcases omitted q u v h with rfl|rfl|e
        · rw [zero_mul,zero_add]
        · cases u <;> simp [quadraticPair]
        · cases u <;> cases v <;> simp [quadraticPair] <;> simp [size] at e <;> omega
  exact (aux _).trans ((quad_combine _).trans (aux ts))

lemma correction_trim (E : Euler x y n) (ts : Terms) :
    correction x y (trimmed n ts) = correction x y ts := by
  have aux (s : Terms) :
      correction x y (s.filter (fun t => decide (keep n t))) = correction x y s := by
    induction s with
    | nil => rfl
    | cons t s ih =>
      obtain ⟨q,u,v⟩ := t
      by_cases h : keep n (q,u,v)
      · rw [List.filter_cons_of_pos (by simpa using h),correction,correction,ih]
      · rw [List.filter_cons_of_neg (by simpa using h),ih,correction]
        rcases omitted q u v h with rfl|rfl|e
        · rw [zero_smul,zero_add]
        · rw [lie_self,smul_zero,zero_add]
        · have z : ⁅u.eval x y,v.eval x y⁆ = 0 :=
            E.ends (depth_anti e (depth_size x y (.bracket u v)))
          rw [z,smul_zero,zero_add]
  exact (aux _).trans ((correction_combine x y _).trans (aux ts))

end HaefligerThurston.Hopf.Dynkin
