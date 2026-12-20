import CutRelative

/-! The projection of the cone homotopy gives an explicit error
formula, also for truncations whose far end is not yet a cycle. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable [Fintype B] (W : Left L M) (X : Matrix L h) (P : Division W B)
    {u z : I →₀ M}

theorem shift_boundary (a : u ∈ W.totalGrade h (n+1)) (e : z ∈ W.totalGrade h n)
    (c : W.run X z = 0) (b : B) :
    W.run (resolved X B) (lift W X P n b u z) =
      place (Prod.mk (b,[])) z + remove (P.solve X (n+1) (line [] (W.run X u - z))) := by
  have d := P.contraction X (start_degree W a e b)
  rw [start_boundary,c,map_zero,add_zero] at d
  rw [lift,anti,eq_sub_of_add_eq d,map_sub,neg_sub,sub_eq_add_neg,add_comm,finish]

theorem relative (a : u ∈ W.totalGrade h (n+1)) (e : z ∈ W.totalGrade h n)
    (f : W.run X u = z) (b : B) :
    W.run (resolved X B) (lift W X P n b u z) = place (Prod.mk (b,[])) z ∧
      lift W X P n b u z ∈ W.totalGrade (height h) (n+1) := by
  have d : W.run X z = 0 := by rw [←f,W.run_sq]
  refine ⟨?_,image_degree W X P a e b⟩
  rw [shift_boundary W X P a e d,f,sub_self,map_zero,map_zero,map_zero,add_zero]

end HaefligerThurston.Cut
