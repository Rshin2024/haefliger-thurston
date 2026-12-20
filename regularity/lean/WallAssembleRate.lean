import WallFullContraction

/-! Width of an augmented contraction built from a controlled filler. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tuples Tuples.Tensor
variable {G I : Type} [Monoid G] {h : I → ℕ} {n m p k r v t M : ℕ}
    {X : Matrix (shape G) h} {x : Col I G}
namespace Mark
variable (a : Mark X) (u : X.Filler)

open Pool
variable {P : Price} {C : Cluster G} {L : Labels h p} {Q : Menu P}

lemma eps_cell (c : (C.pool Q).cell L k x) : a.eps x = 0 ∨ a.eps x = 1 := by
  obtain ⟨i,g,_,⟨V,n,d,_,t,r,w,rfl⟩,rfl⟩ := c
  rw [Mark.eps,weight_val]
  by_cases e : a.at0 = i
  · subst i
    rw [single_eq_same]
    rcases Test.eps_entry (C:=C) (n:=n) ⟨V,d,t,r,w,rfl⟩ with u|u
    · exact .inl u
    · exact .inr u.2
  · left;rw [Finsupp.single_eq_of_ne e,map_zero]

lemma reduce_packet (root : ∀ j, L.ok j a.at0) (z : (C.pool Q).packet L k x) :
    (C.pool Q).packet L (k+1) (a.reduce x) := by
  have c : Terms ((C.pool Q).cell L k) (P.w k*2) (a.reduce x) := by
    apply Terms.map z a.reduce
    intro v b
    rw [reduce_val]
    rcases a.eps_cell b with h|h
    · rw [h,zero_smul,sub_zero]
      exact (Terms.single b).enlarge (by decide)
    · rw [h,one_zsmul]
      exact (Terms.single b).sub (Terms.single ⟨a.at0,1,root k,(C.pool Q).unit k,rfl⟩)
  rw [mul_two] at c
  exact (c.relax (fun _ => cell_raise (Nat.le_succ _))).enlarge (P.plus _)

def charge (r v : ℕ) : ℕ → ℕ
  | 0 => 1+v
  | n+1 => r+3+charge r v n+1+v

lemma charge_mono (r v : ℕ) : Monotone (charge r v) :=
  monotone_nat_of_le_succ (fun i => by rw [charge];omega)

theorem partial_rate (root : ∀ j, L.ok j a.at0) (d : (C.pool Q).rows L X.row r)
    (g : (C.pool Q).fast L X u v)
    (e : n < p) (f : x ∈ graded (shape G) h n) (w : (C.pool Q).packet L k x) :
    (C.pool Q).packet L (k+charge r v n) (a.partialH u n x) := by
  induction n generalizing k x with
  | zero =>
    rw [low_val,charge,←add_assoc]
    exact g 0 e _ _ (a.reduce_gr f) (a.reduce_packet root w)
  | succ n ih =>
    have h' := ih (Nat.lt_of_succ_lt e) (X.grade f) (total_safe d w)
    have c : x - a.partialH u n (X.d x) ∈ graded (shape G) h (n+1) :=
      AddSubgroup.sub_mem _ f (a.deg_partial u (n:=n) (X.grade f))
    have y := packet_sub (widen (show k ≤ k+r+3+charge r v n by omega) w) h'
    rw [higher_val,charge,show k+(r+3+charge r v n+1+v) = k+r+3+charge r v n+1+v by omega]
    exact g _ e _ _ c y

end Mark
end HaefligerThurston.Wall
