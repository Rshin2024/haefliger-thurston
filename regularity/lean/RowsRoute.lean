import RowsLocal

/-! Composition of schedules with a common width and common alphabet. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
variable {G : Type} [Group G]

def Safe (A : G → Prop) (W : ℕ) (u : Word G) := u.length ≤ W ∧ RowIn A u

def Route (R : List Rule) (A : G → Prop) (W n : ℕ) (u v : Word G) :=
  ∃ p : ℕ → Word G, p 0 = u ∧ (∀ i ≥ n, p i = v) ∧
    (∀ i, Safe A W (p i)) ∧ (∀ i, Step R A (p i) (p (i+1)))

variable {A : G → Prop} {R : List Rule} {u v z : Word G} {W n m : ℕ}

lemma Route.idle (e : A 1) (h : Safe A W u) : Route R A W n u u :=
  ⟨fun _ => u,rfl,fun _ _ => rfl,fun _ => h,fun _ => Step.refl e u⟩

lemma Route.one (e : A 1) (h : Safe A W u) (k : Safe A W v) (s : Step R A u v) :
    Route R A W 1 u v := by
  refine ⟨fun i => if i=0 then u else v,rfl,fun i hi => by simp [show i ≠ 0 by omega],?_,?_⟩
  · intro i;dsimp only;split <;> assumption
  · intro i
    cases i
    · exact s
    · exact Step.refl e v

lemma Route.mono (p : Route R A W n u v) {W' n' : ℕ} (hw : W ≤ W') (hn : n ≤ n') :
    Route R A W' n' u v := by
  obtain ⟨p,a,b,s,t⟩ := p
  exact ⟨p,a,fun i h => b _ (hn.trans h),fun i => ⟨(s i).1.trans hw,(s i).2⟩,t⟩

lemma Route.append (p : Route R A W n u v) (q : Route R A W m v z) :
    Route R A W (n+m) u z := by
  obtain ⟨p,p₀,p₁,hp,tp⟩ := p
  obtain ⟨q,q₀,q₁,hq,tq⟩ := q
  refine ⟨fun i => if i ≤ n then p i else q (i-n),by simp [p₀],?_,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · rw [p₁ _ (by omega), ←q₀,q₁ _ (by omega)]
    · exact q₁ _ (by omega)
  · intro i;dsimp only;split
    · exact hp _
    · exact hq _
  · intro i
    dsimp only
    by_cases h : i < n
    · rw [ite_eq_left h.le,ite_eq_left (by omega)]
      exact tp i
    · have ge : n ≤ i := by omega
      have e : (if i ≤ n then p i else q (i-n)) = q (i-n) := by
        split
        · rw [p₁ _ ge, Nat.sub_eq_zero_of_le (by omega), q₀]
        · rfl
      rw [e,ite_eq_right (by omega),show i+1-n=i-n+1 by omega]
      exact tq _

lemma Route.eq_val (p : Route R A W n u v) : val u = val v := by
  obtain ⟨p,a,b,_,t⟩ := p
  have eq (j : ℕ) : val (p j) = val u := by
    induction j with
    | zero => rw [a]
    | succ j ih => exact (t j).1.symm.trans ih
  rw [←b n le_rfl,eq]

omit [Group G] in
@[simp] lemma clean_cat (p q : Word G) : RowIn A (p++q) ↔ RowIn A p ∧ RowIn A q := by
  simp only [RowIn,List.mem_append,or_imp,forall_and]
  tauto

omit [Group G] in
@[simp] lemma clean_cons (a : G × G) (p : Word G) :
    RowIn A (a::p) ↔ (A a.1 ∧ A a.2) ∧ RowIn A p := by
  simp only [RowIn,List.mem_cons,or_imp,forall_and,forall_eq]
  tauto

omit [Group G] in
@[simp] lemma clean_nil : RowIn A [] := fun _ h => False.elim (by simp at h)

lemma clean_zeros (e : A 1) (n : ℕ) : RowIn A (zeros G n) := by
  induction n with
  | zero => exact clean_nil
  | succ n ih => exact (clean_cons ..).mpr ⟨⟨e,e⟩,ih⟩

end HaefligerThurston.Rows
