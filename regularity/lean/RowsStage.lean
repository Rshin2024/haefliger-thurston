import RowsClear

/-! Length and time of a stage depend only on the original length and
the finite book, and are uniform over all evaluations. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite

def width (B : Book) (m : ℕ) := (2*B.J+1)*mixedLength B m + B.w
def output (B : Book) (m : ℕ) := 2*B.J*mixedLength B m
def duration (B : Book) (m : ℕ) :=
  (1+m+1+mixedLength B m) * budget B.rules (width B m)

lemma input_le (B : Book) (m : ℕ) : m ≤ width B m := by
  have t := Nat.le_mul_of_pos_left m (block_ge B)
  unfold width
  rw [Nat.add_mul,one_mul]
  unfold mixedLength at *
  omega

lemma output_le (B : Book) (m : ℕ) : output B m ≤ width B m := by
  unfold output width
  rw [Nat.add_mul]
  omega

lemma duration_pos (B : Book) (m : ℕ) : 0 < duration B m := by
  unfold duration budget
  positivity

variable {G : Type} [Group G] {A N : G → Prop} {M : G × G → Prop}
  {active : G → G → G → Prop} {S : G → Word G} {B : Book} {u : Word G}

theorem Allowed.stage (d : Allowed B A N M active S)
    (hu : RowIn A u) (f : Follows active 1 u) (z : val u = 1) :
    ∃ v : Word G, v.length = output B u.length ∧ val v = 1 ∧ RowIn N v ∧
      Route B.rules A (width B u.length) (duration B u.length) u v := by
  obtain ⟨l,hl,hm,p⟩ := d.collect (W:=width B u.length) u hu f z
    (by unfold width;rw [Nat.add_mul,one_mul];omega)
  obtain ⟨v,hv,hn,q⟩ := d.clear (W:=width B u.length) [] l clean_nil hm
    (by simp only [List.length_nil,zero_add,hl,width];omega)
  rw [List.nil_append,hl] at q
  rw [List.length_nil,zero_add,hl] at hv
  refine ⟨v,hv,q.eq_val.symm.trans (p.eq_val.symm.trans z),hn,?_⟩
  rw [duration,Nat.add_mul]
  exact p.append q

lemma mixed_linear (B : Book) (m : ℕ) :
    mixedLength B m ≤ mixedLength B 1 * (m+1) := by
  unfold mixedLength
  rw [Nat.mul_one,Nat.mul_succ,Nat.add_mul,Nat.add_mul]
  omega

lemma width_linear (B : Book) (m : ℕ) :
    width B m ≤ width B 1 * (m+1) := by
  unfold width
  rw [Nat.add_mul _ B.w, Nat.mul_assoc _ (mixedLength B 1)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (mixed_linear _ _)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))

lemma budget_linear (B : Book) (m : ℕ) :
    budget B.rules (width B m) ≤ budget B.rules (width B 1)*(m+1) := by
  have h : width B m + 1 ≤ (width B 1 + 1)*(m+1) := by
    rw [Nat.add_mul,one_mul]
    have := width_linear B m
    omega
  have e := Nat.mul_le_mul_left (capacity B.rules) h
  rw [←Nat.mul_assoc] at e
  unfold budget
  rw [Nat.add_mul, Nat.add_mul,one_mul]
  omega

lemma duration_quadratic (B : Book) (m : ℕ) :
    duration B m ≤ duration B 1 * (m+1)^2 := by
  unfold duration
  rw [pow_two,mul_mul_mul_comm]
  apply Nat.mul_le_mul _ (budget_linear B m)
  rw [Nat.add_mul]
  have e := mixed_linear B m
  omega

end HaefligerThurston.Rows
