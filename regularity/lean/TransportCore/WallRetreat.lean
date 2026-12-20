import FiniteDirect.Refinement

/-! Summing the correction to a chain retraction. A prescribed
operator h need only kill the target and decrease a filtration
modulo the target. No splitting is required. -/
noncomputable section
namespace FiniteOrderTools.Wall
open FiniteOrderTools.Refinement
variable {V U : Type} [AddCommGroup V] [AddCommGroup U]
    {c : Differential V} {b : Differential U} {n m r : ℕ} {z : V}


structure Retreat (c : Differential V) where
  h : V →+ V
  J : AddSubgroup V
  stable : ∀ x ∈ J, c.d x ∈ J
  off : ∀ x ∈ J, h x = 0

namespace Retreat
variable (T : Retreat c)

def q := (AddMonoidHom.id _) - c.d.comp T.h - T.h.comp c.d

lemma q_value (x : V) : T.q x = x - c.d (T.h x) - T.h (c.d x) := rfl

lemma q_chain (x : V) : c.d (T.q x) = T.q (c.d x) := by
  rw [q_value,map_sub,map_sub,c.sq,q_value,c.sq,map_zero,sub_zero,sub_zero]

lemma q_fixed (e : z ∈ T.J) : T.q z = z := by
  rw [q_value,T.off _ e,T.off _ (T.stable _ e),map_zero,sub_zero,sub_zero]

def step : ℕ → V →+ V
  | 0 => AddMonoidHom.id _
  | n+1 => T.q.comp (step n)

def walk : ℕ → V →+ V
  | 0 => 0
  | n+1 => walk n + T.h.comp (T.step n)

lemma step_zero (x : V) : T.step 0 x = x := rfl
lemma step_succ (n : ℕ) (x : V) : T.step (n+1) x = T.q (T.step n x) := rfl
lemma walk_zero (x : V) : T.walk 0 x = 0 := rfl
lemma walk_succ (n : ℕ) (x : V) : T.walk (n+1) x = T.walk n x + T.h (T.step n x) := rfl

lemma step_next (n : ℕ) (x : V) : T.step (n+1) x = T.step n (T.q x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step_succ _ (n+1),ih,step_succ]

lemma step_chain (n : ℕ) (x : V) : c.d (T.step n x) = T.step n (c.d x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step_succ,q_chain,ih,step_succ]

lemma telescope (n : ℕ) (x : V) :
    c.d (T.walk n x) + T.walk n (c.d x) = x - T.step n x := by
  induction n with
  | zero => simp only [walk_zero,step_zero,map_zero,sub_self,add_zero]
  | succ n ih =>
    rw [walk_succ,map_add,walk_succ,←step_chain,step_succ,q_value,
        add_add_add_comm,ih]
    abel

lemma stabilize (e : T.step n z ∈ T.J) (a : n ≤ m) :
    T.step m z = T.step n z ∧ T.walk m z = T.walk n z := by
  induction m,a using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ i _ ih =>
    rw [step_succ,walk_succ,ih.1,ih.2,T.q_fixed e,T.off _ e,add_zero]
    exact ⟨rfl,rfl⟩

def Stops := ∀ x, ∃ n, T.step n x ∈ T.J
end Retreat
end FiniteOrderTools.Wall
