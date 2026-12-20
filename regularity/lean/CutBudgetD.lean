import CutBudgetH

/-! Counts for all three parts of the total differential. -/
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


lemma cost_D (t : k<K) (hn : n≤p+2) (u : Terms (cell h E.Q k n) b v) :
    Terms (cell h E.Q (k+1) (n-1)) (b * dCost p a) (run W X B v) := by
  apply u.map
  rintro _ ⟨⟨l,i⟩,m,z,w,g,rfl⟩
  change l.length + h i + m=n at w
  change E.Q k l i m z at g
  rw [run_single,dCost]
  refine Terms.add (Terms.add ?_ ?_) ?_
  · apply Terms.enlarge _ (by omega : l.length ≤ p+2)
    apply Diagram.Grid.counted (Diagram.Grid.faces_width l) (tensor (single i z))
    intro c hc
    rw [tensor_word,line_one]
    have y := hc.length
    exact one_cell (by omega) (E.less (E.mono (Nat.le_succ _) t g) hc)
  · cases m with
    | zero =>
      rw [E.zero t g,map_zero,single_zero]
      exact Terms.empty
    | succ m =>
      exact send_cell (by omega : l.length + h i + (m+1-1) = n-1)
        ((E.down t (by omega) g).signed _)
  · by_cases r : h i=0
    · rw [Left.row_zero X i r,map_zero,AddMonoidHom.zero_apply,map_zero,map_zero]
      exact Terms.empty
    have e := send_line (show l.length + (h i+m-1) = n-1 by omega)
      (E.actor t (by omega) g)
    rw [sign_natural]
    exact e.signed _

lemma price_Q (h₀ : 1 ≤ n) (t : k+2≤K) (hn : n≤p+1) (u : Terms (cell h E.Q k n) b v) :
    Terms (cell h E.Q (k+2) n) (b * qCost B p a) ((P.retreat X).q v) := by
  change Terms _ _ (v-run W X B (P.totalH h v) - P.totalH h (run W X B v))
  have r := E.cost_D (k:=k+1) t (Nat.succ_le_succ hn) (E.cost_H (by omega) hn u)
  rw [qCost,Nat.mul_add,Nat.mul_add,mul_one,←mul_assoc,←mul_assoc]
  refine (Terms.sub (E.weaken (by omega) t u) r).sub ?_
  have g := E.cost_H (k:=k+1) (n:=n-1) t (by omega) (E.cost_D (by omega) (by omega) u)
  rwa [Nat.sub_add_cancel (show 1≤n by omega)] at g

end Budget
end HaefligerThurston.Cut
