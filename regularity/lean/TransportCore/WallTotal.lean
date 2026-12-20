import TransportCore.WallDiagonal

/-! The differential of the free module. The triangular part is
specified only on the generating column of each basis element. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}

def primary (D : DGA A) (h : I → ℕ) : (I →₀ A) →+ (I →₀ A) :=
  diag (fun i => (sign A (h i)).comp D.d)

def total (D : DGA A) (h : I → ℕ) (g : I → I →₀ A) := primary D h + extend g

def Decreases (h : I → ℕ) (g : I → I →₀ A) := ∀ i, g i ∈ low A h (h i)
def Weights (L : Shape D) (h : I → ℕ) (g : I → I →₀ A) :=
  ∀ i, g i ∈ graded L h (h i - 1)

lemma p_coeff (D : DGA A) (h : I → ℕ) (a : I →₀ A) (i : I) :
    primary D h a i = sign A (h i) (D.d (a i)) := diag_coeff _ _ _

lemma total_single (D : DGA A) (h : I → ℕ) (g : I → I →₀ A) (i : I) (a : A) :
    total D h g (single i a) =
      single i (sign _ (h i) (D.d a)) + act a (g i) := by
  rw [total,AddMonoidHom.add_apply,extend_single]
  exact congrArg (· + act a (g i)) (diag_single _ i a)

lemma total_basis (D : DGA A) (h : I → ℕ) (g : I → I →₀ A) (i : I) :
    total D h g (single i 1) = g i := by
  rw [total_single,D.d_one,map_zero,single_zero,act_one,zero_add]

lemma sign_left (i : ℕ) (x y : A) : sign A i (x*y) = sign A i x * y :=
  (sign_natural i (AddMonoidHom.mulRight y) x).symm

lemma sign_right (i : ℕ) (x y : A) : sign A i (x*y) = x * sign A i y :=
  (sign_natural i (AddMonoidHom.mulLeft x) y).symm

lemma signed_sum (i j : ℕ) (a : A) : sign A (i+j) a = sign A i (sign A j a) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add,sign_succ,sign_succ,ih]

lemma sign_reindex {x : A} {i : I} (a : z ∈ graded L h n) (e : z i ≠ 0) :
    sign A (h i) (D.s (z i)*x) = z i*sign A n x := by
  obtain ⟨t,v⟩ := degree_entry a i (mem_support_iff.mpr e)
  rw [L.parity v,sign_left,←signed_sum,Nat.add_sub_of_le t,←sign_left,sign_right]

theorem total_right (a : z ∈ graded L h n) (g : I → I →₀ A) (x : A) :
    total D h g (act x z) =
      act x (total D h g z) + act (sign A n (D.d x)) z := by
  rw [total,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add (act x),extend_act]
  rw [add_right_comm]
  congr 1
  ext i
  rw [p_coeff,act_coeff,D.Leibniz,map_add,add_apply,act_coeff,act_coeff,p_coeff,sign_left]
  by_cases e : z i = 0
  · simp [e]
  · rw [sign_reindex a e]

end FiniteOrderTools.Wall
