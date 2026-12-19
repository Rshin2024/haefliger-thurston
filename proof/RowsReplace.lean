import RowsBlanks

/-! A bounded block may change length. Budget for the conversion from
concatenations to slot transitions is linear in the whole width. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
variable {G : Type} [Group G] {A : G → Prop} {R : List Rule}
  {u v p q : Word G} {W m n : ℕ} {r : Rule}

def capacity (R : List Rule) := (R.map Rule.width).sum
def budget (R : List Rule) (W : ℕ) := capacity R * (W+1) + 1 + capacity R * (W+1)

lemma cap_le {r : Rule} (h : r ∈ R) : r.width ≤ capacity R := by
  induction R with
  | nil => simp at h
  | cons a R ih =>
    change r.width ≤ a.width + capacity R
    rcases List.mem_cons.mp h with rfl|e
    · omega
    · exact (ih e).trans (Nat.le_add_left _ _)

lemma safe_pad (e : A 1) (i : RowIn A p) (j : RowIn A u) (k : RowIn A q)
    (n : ℕ) (h : p.length+u.length+n+q.length ≤ W) :
    Safe A W (p++(u++zeros G n)++q) := by
  refine ⟨by simp only [List.length_append,zero_count];omega,?_⟩
  exact (clean_cat ..).mpr ⟨(clean_cat ..).mpr
    ⟨i,(clean_cat ..).mpr ⟨j,clean_zeros e n⟩⟩,k⟩

theorem replacement (e : A 1) (hr : r ∈ R) (h : Uses r A u v)
    (s : Safe A W (p++u++q)) (t : Safe A W (p++v++q)) :
    Route R A W (budget R W) (p++u++q) (p++v++q) := by
  obtain ⟨hu,hv⟩ := h.lengths
  have l : u.length ≤ r.width := hu.trans_le (le_max_left _ _)
  have k : v.length ≤ r.width := hv.trans_le (le_max_right _ _)
  obtain ⟨a,h₁⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨b,h₂⟩ := Nat.exists_eq_add_of_le k
  obtain ⟨s₁,s₂⟩ := s
  obtain ⟨t₁,t₂⟩ := t
  simp only [List.length_append] at s₁ t₁
  simp only [clean_cat] at s₂ t₂
  have hd : p.length+r.width+q.length ≤ W := by
    rw [Rule.width]
    omega
  have ha := safe_pad (W:=W) e s₂.1.1 s₂.1.2 s₂.2 a (by omega)
  have hb := safe_pad (W:=W) e t₂.1.1 t₂.1.2 t₂.2 b (by omega)
  have d := local_step (R:=R) (by simp [extra,hr]) h p q h₁.symm h₂.symm
  have step := Route.one e ha hb d
  rw [←List.append_assoc p u,←List.append_assoc p v] at step
  have pre := (blanks (R:=R) (W:=W) (n:=a) e (p++u) q
    ((clean_cat ..).mpr s₂.1) s₂.2 (by rw [List.length_append];omega)).1
  have post := (blanks (R:=R) (W:=W) (n:=b) e (p++v) q
    ((clean_cat ..).mpr t₂.1) t₂.2 (by rw [List.length_append];omega)).2
  apply ((pre.append step).append post).mono le_rfl
  have hc := cap_le hr
  unfold budget
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (show a ≤ capacity R by omega) (by omega)) le_rfl)
    (Nat.mul_le_mul (by omega) (by omega))

end HaefligerThurston.Rows
