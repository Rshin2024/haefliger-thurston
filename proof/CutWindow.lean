import CutPropagation

/-! Transfer of exact windows through one cut coordinate. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable {lev : I → ℕ} {c : ℕ}

variable {u : ℕ → I →₀ M} {z : I →₀ M}

lemma target_grade (f : Filling lev (W.totalGrade h (n+1)) (W.run X) u z) :
    z ∈ W.totalGrade h n := by
  intro i
  rw [←f.edge (lev i+1) i (Nat.lt_succ_self _)]
  exact W.run_grade X (f.degree _) i

lemma target_cycle (a : Nearby X lev c)
    (f : Filling lev (W.totalGrade h (n+1)) (W.run X) u z) : W.run X z = 0 := by
  apply Finsupp.ext
  intro i
  let m := lev i+1
  have b : W.run X (u (m+c)) - z ∈ far M lev (m+c) := far_sub.mpr (f.edge (m+c))
  have w := far_step X W a b
  rw [map_sub,W.run_sq,zero_sub] at w
  have e := far_iff.mp w i (Nat.lt_succ_self (lev i))
  rw [Finsupp.neg_apply,neg_eq_zero] at e
  exact e

namespace Division
variable [Fintype B] (P : Division W B) (b : B)
    (a : Nearby X lev c) (f : Filling lev (W.totalGrade h (n+1)) (W.run X) u z)

def raisedSum (X : Matrix L h) (n c : ℕ) (u : ℕ → I →₀ M) (z : I →₀ M) (m : ℕ) :=
  lift W X P n b (u (m+radius n c)) z

include a f

lemma raised_window : Window (time lev) (P.raisedSum b X n c u z) := by
  intro m k w
  apply far_sub.mp
  have t := far_sub.mpr (f.stable (m+radius n c) (k+radius n c) (Nat.add_le_add_right w _))
  have g := P.solve_far (n:=n) (m:=m) a t
  rw [map_sub,map_sub,map_sub] at g
  unfold raisedSum lift coneInput
  rw [map_sub,map_sub,map_sub,map_sub,sub_sub_sub_cancel_right]
  exact g

lemma raised_edge (m : ℕ) (p : Index B I) (e : time lev p < m) :
    W.run (resolved X B) (P.raisedSum b X n c u z m) p = place (Prod.mk (b,[])) z p := by
  have y := P.solve_far (n:=n) (m:=m) a (far_sub.mpr (f.edge (m+radius n c)))
  rw [raisedSum,shift_boundary W X P (f.degree _) (target_grade f) (target_cycle a f),
    Finsupp.add_apply,far_iff.mp y p e,add_zero]

theorem transfer :
    Filling (time lev) (W.totalGrade (height h) (n+1)) (W.run (resolved X B))
      (P.raisedSum b X n c u z) (place (Prod.mk (b,[])) z) :=
  ⟨fun _ => image_degree W X P (f.degree _) (target_grade f) b,
    P.raised_window b a f,P.raised_edge b a f⟩

end Division
end HaefligerThurston.Cut
