import FiniteSlotPrimitive

/-!
# Completing a partial contraction on finitely many faces
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Equations
open Placement.Linear (Model)
open Placement.Linear.Model Refinement

variable {M : Model} {A : Action M} {J : Type} {n m p : ℕ} {z : M.A}
  {Q : Equations A J} {F : Faces M} {P R : M.A →+ M.A}

def update (P R : M.A →+ M.A) (n : ℕ) :=
  Model.extend (M:=M) (fun m x => if m = n then R (gen x) else P (gen x))

lemma update_old (P R : M.A →+ M.A) (e : m < n) (h : z ∈ M.block m) :
    update P R n z = P z := by
  apply eq_of_span (f:=update P R n) (g:=P) _ h
  rintro _ ⟨x,rfl⟩
  rw [update,extend_gen,ite_eq_right e.ne]

lemma update_new (P R : M.A →+ M.A) (h : z ∈ M.block n) : update P R n z = R z := by
  apply eq_of_span (f:=update P R n) (g:=R) _ h
  rintro _ ⟨x,rfl⟩
  rw [update,extend_gen,ite_eq_left rfl]

lemma Primitive.step (h : Q.Primitive F (n+1) P) (hs : Q.Fills (n+1)) :
    ∃ L, Q.Primitive F (n+2) L := by
  obtain ⟨R,e⟩ := h.extend hs
  refine ⟨update P R (n+1),?_⟩
  constructor
  · intro m hm z hf hz
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | he
    · rw [update_new P R (F.block hf)]
      exact (e _ hf hz).1
    rw [update_old P R he (F.block hf)]
    exact h.compact m he _ hf hz
  · intro m hm z hf hz
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | he
    · rw [update_new P R (F.block hf),update_old P R (Nat.lt_succ_self _) (F.block (F.down hf))]
      exact (e _ hf hz).2.1
    rw [update_old P R he (F.block hf)]
    cases m with
    | zero =>
      rw [d_bottom (F.block hf),map_zero,Q.compact.ker_zero hz,map_zero,map_zero,add_zero]
    | succ m =>
      rw [update_old P R (Nat.lt_of_succ_lt he) (F.block (F.down hf))]
      exact h.formula _ he _ hf hz
  intro m hm z hf hz j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | he
  · rw [update_new P R (F.block hf)]
    exact (e _ hf hz).2.2 j hj
  rw [update_old P R he (F.block hf)]
  exact h.sheet _ he _ hf hz j hj

theorem primitive (F : Faces M) (h : ∀ i, 0 < i → i < p → Q.Fills i) :
    ∃ P, Q.Primitive F p P := by
  induction p with
  | zero => exact ⟨0,⟨by simp,by simp,by simp⟩⟩
  | succ p ih =>
    cases p with
    | zero => exact ⟨0,Primitive.one Q F⟩
    | succ n =>
      obtain ⟨P,hp⟩ := ih (fun i e f => h i e (Nat.lt_succ_of_lt f))
      exact hp.step (h _ (Nat.succ_pos _) (Nat.lt_succ_self _))

end HaefligerThurston.FiniteSlot.Equations
