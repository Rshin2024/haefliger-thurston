import CutBudgetD

/-! A single explicit width for the primitive and its residual.
The exponent depends only on total degree. -/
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


lemma price_walk (r : ℕ) (t : 2*r≤K) (u : Terms (cell h E.Q 0 (p+1)) b v) :
    Terms (cell h E.Q (2*r) (p+1)) (b * expense B p a ^ r) ((P.retreat X).step r v) ∧
    Terms (cell h E.Q (2*r) (p+2)) (b * expense B p a ^ r) ((P.retreat X).walk r v) := by
  induction r with
  | zero =>
    rw [Retreat.walk_zero,Retreat.step_zero,mul_zero,pow_zero,mul_one]
    exact ⟨u,Terms.empty⟩
  | succ r ih =>
    rw [Nat.mul_succ] at t
    obtain ⟨d,f⟩ := ih (by omega)
    rw [Retreat.step_succ,Retreat.walk_succ,Nat.mul_succ,pow_succ,←mul_assoc]
    refine ⟨(E.price_Q (by omega) t le_rfl d).enlarge ?_,?_⟩
    · apply Nat.mul_le_mul_left
      unfold expense;omega
    have q := E.weaken (show 2*r ≤ 2*r+2 by omega) t f
    have y := E.weaken (show 2*r+1 ≤ 2*r+2 by omega) t (E.cost_H (by omega) le_rfl d)
    apply (q.add y).enlarge
    exact (show b * expense B p a ^ r + b * expense B p a ^ r * hCost B a =
      b * expense B p a ^ r * (1 + hCost B a) by rw [mul_add,mul_one]).le.trans
      (Nat.mul_le_mul_left _ (by unfold expense;omega))

end Budget

def passes (p : ℕ) := 2*(p+1)+1
def steps (p : ℕ) := 2*passes p
def charge (B : Type) [Fintype B] (p a : ℕ) := expense B p a ^ passes p

def restrict (Q : ℕ → List B → I → ℕ → M → Prop) (k : ℕ) (p : Index B I) :=
  Q k (embed p).1 p.2

omit [Fintype B] in
lemma remove_cost {Q : ℕ → List B → I → ℕ → M → Prop} {v : Col B I M}
    (u : Terms (cell h Q k (n+1)) b v) :
    Terms (entry (height h) (restrict Q k) n) b (remove v) := by
  rw [←mul_one b]
  apply u.map
  rintro _ ⟨⟨l,i⟩,m,z,e,y,rfl⟩
  cases l with
  | nil => rw [remove_nil];exact Terms.empty
  | cons c l =>
    rw [remove_cons]
    refine Terms.single ⟨((c,l),i),m,z,?_,y,rfl⟩
    dsimp only [height,degree,List.length_cons] at *
    omega

end HaefligerThurston.Cut
