import CutBudget

/-! Expense of the vertical prism and of all the chosen cut summands. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable {p K a b j : ℕ}


lemma accumulate {Q : M → Prop} {f : B → M} (S : Finset B)
    (u : ∀ i ∈ S, Terms Q a (f i)) : Terms Q (S.card * a) (∑ i∈S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Terms.empty
  | @insert i S e ih =>
    rw [Finset.card_insert_of_notMem e,Nat.succ_mul,add_comm,Finset.sum_insert e]
    exact (u i (Finset.mem_insert_self ..)).add (ih fun x hx =>
      u x (Finset.mem_insert_of_mem hx))

lemma send_cell {Q : ℕ → List B → I → ℕ → M → Prop} {z : M}
    (e : l.length + h i + m = n) (t : Terms (Q k l i m) a z) :
    Terms (cell h Q k n) a (single (l,i) z) :=
  t.change (singleAddHom _) (fun _ b => one_cell e b)

lemma send_line {Q : ℕ → List B → I → ℕ → M → Prop} {z : I →₀ M}
    (e : l.length + m = n) (t : Terms (entry h (Q k l) m) a z) :
    Terms (cell h Q k n) a (line l z) := by
  apply t.change
  rintro _ ⟨i,d,y,j,r,rfl⟩
  rw [line_one]
  exact one_cell (by omega) r

variable [Fintype B] {P : Division W B}
namespace Budget
variable (E : Budget X P p K a) {v : Col B I M}

lemma weaken (e : k≤j) (t : j≤K) (u : Terms (cell h E.Q k n) b v) :
    Terms (cell h E.Q j n) b v := by
  apply u.relax
  rintro _ ⟨⟨l,i⟩,m,z,w,g,rfl⟩
  exact one_cell w (E.mono e t g)

lemma cost_H (t : k<K) (hn : n≤p+1) (u : Terms (cell h E.Q k n) b v) :
    Terms (cell h E.Q (k+1) (n+1)) (b * hCost B a) (P.totalH h v) := by
  apply u.map
  rintro _ ⟨⟨l,i⟩,m,z,w,g,rfl⟩
  change l.length + h i + m=n at w
  rw [Division.totalH_one,hCost]
  apply Terms.add
  · exact send_cell (by omega) ((E.rise t (by omega) g).signed _)
  · apply accumulate
    intro c _
    exact send_cell (by rw [List.length_cons];omega) (E.cut t c (by omega) g)

end Budget
end HaefligerThurston.Cut
