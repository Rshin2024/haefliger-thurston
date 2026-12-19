import CutBudgetWalk
import CutFilling

/-! Quantitative relative lifting in a single time window. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable {p K a b j : ℕ}

variable [Fintype B] {P : Division W B}
namespace Budget
variable (E : Budget X P p K a) {v : Col B I M}


theorem bound (e : steps p ≤ K) (u : Terms (cell h E.Q 0 (p+1)) b v) :
    Terms (entry (height h) (restrict E.Q (steps p)) (p+1)) (b*charge B p a)
      (remove (P.solve X (p+1) v)) :=
  remove_cost (E.price_walk (passes p) e u).2

theorem transfer (e : steps p ≤ K) {u z : I →₀ M} (c : B)
    (w : Terms (entry h (E.Q 0 []) (p+1)) b u)
    (q : Terms (entry h (E.Q 0 [c]) p) j z) :
    Terms (entry (height h) (restrict E.Q (steps p)) (p+1))
      ((b+j)*charge B p a) (lift W X P p c u z) :=
  E.bound e ((send_line (Nat.zero_add _) w).sub (send_line (Nat.add_comm 1 p) q))

end Budget

lemma entry_degree {Q : I → ℕ → M → Prop} {z : I →₀ M} (W : Left L M)
    (v : ∀ i d a, Q i d a → a ∈ W.grade d) (w : Terms (entry h Q n) b z) :
    z ∈ W.totalGrade h n := by
  apply w.mem
  rintro _ ⟨i,d,a,e,g,rfl⟩
  exact W.single_grade e (v _ _ _ g)

lemma supported_entry {Q : I → ℕ → M → Prop} {z : I →₀ M} {R : I → Prop}
    (v : ∀ i d a, Q i d a → R i) (w : Terms (entry h Q n) b z) :
    z ∈ over M R := by
  apply w.mem
  rintro _ ⟨i,d,a,_,g,rfl⟩
  exact over_one _ (v _ _ _ g)

end HaefligerThurston.Cut
