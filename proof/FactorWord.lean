import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact commutator replacement

Input patches are listed in increasing order j. Their product is evaluated
in decreasing order, whereas the correction word is evaluated in increasing
order. Its first entries are independent of every moving factor.
-/

namespace HaefligerThurston.Factor.Word
open List
open scoped commutatorElement

variable {G : Type*} [Group G]

def word : List (G × G) → G
  | [] => 1
  | (A,V) :: t => ⁅A,V⁆ * word t

def fragments : List (G × G) → G
  | [] => 1
  | (_,V) :: t => fragments t * V

def expanded : List (G × G) → G
  | [] => 1
  | (A,V) :: t => expanded t * (A * V * A⁻¹)

def correction : List (G × G) → List (G × G)
  | [] => []
  | (A,V) :: t => (A⁻¹, A * (fragments t * V) * A⁻¹) :: (A,fragments t) :: correction t

def fixed (as : List G) : List G := as.flatMap fun A => [A⁻¹,A]

theorem fixed_entries (l : List (G × G)) :
    (correction l).map Prod.fst = fixed (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨A,V⟩
    simp only [correction, map_cons, ih, fixed, flatMap_cons, cons_append, nil_append]

theorem correction_length (l : List (G × G)) :
    (correction l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨A,V⟩
    simp only [correction, length_cons, ih]
    omega

theorem conjugated (U V A : G) :
    ⁅A⁻¹,A*(U*V)*A⁻¹⁆ * ⁅A,U⁆ = U * ⁅V,A⁆ * U⁻¹ := by
  simp only [commutatorElement_def]
  group

theorem correct (l : List (G × G)) :
    word (correction l) = fragments l * (expanded l)⁻¹ := by
  induction l with
  | nil => simp [word, correction, fragments, expanded]
  | cons p t ih =>
    rcases p with ⟨A,V⟩
    rw [correction, word, word, ← mul_assoc, conjugated, ih, fragments, expanded,
      commutatorElement_def]
    group

theorem append (l k : List (G × G)) : word (l ++ k) = word l * word k := by
  induction l with
  | nil => simp [word]
  | cons p t ih =>
    rcases p with ⟨A,V⟩
    simp only [cons_append, word, ih, mul_assoc]

theorem recover {H Y : G} {l k : List (G × G)}
    (h : H = word l * fragments k) (ht : H = Y * expanded k) :
    word (l ++ correction k) = Y := by
  rw [append, correct, ← mul_assoc, ← h, ht]
  group

noncomputable section

/-- A fixed number of tame product costs. No dependence on the smoothing
parameter or the input occurs in this recursion. -/
def cost (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => K * (cost K m + 1)

lemma cost_nn {K : ℝ} (hk : 1 ≤ K) (m : ℕ) : 0 ≤ cost K m := by
  have h0 := zero_le_one.trans hk
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [cost]; positivity

lemma cost_step {K : ℝ} (hk : 1 ≤ K) (m : ℕ) : cost K m ≤ cost K (m+1) := by
  rw [cost]
  nlinarith [cost_nn hk m]

/-- Only the substitution bounds for the actual suffixes and their
conjugations are needed. -/
def Tame (N : G → ℝ) (K H : ℝ) (l : List (G × G)) : Prop :=
  ∀ A V t, (A,V) :: t <:+ l →
    N (fragments t * V) ≤ K * (N (fragments t) + H) ∧
    N (A * (fragments t * V) * A⁻¹) ≤ K * N (fragments t * V)

theorem correction_bound {N : G → ℝ} {K H : ℝ} {l : List (G × G)}
    (hn : N 1 = 0) (hk : 1 ≤ K) (hh : 0 ≤ H) (ht : Tame N K H l) :
    N (fragments l) ≤ cost K l.length * H ∧
    ∀ z ∈ correction l, N z.2 ≤ K * cost K l.length * H := by
  have h0 := zero_le_one.trans hk
  induction l with
  | nil => simp [fragments, cost, hn, correction]
  | cons p t ih =>
    rcases p with ⟨A,V⟩
    obtain ⟨hb, hc⟩ := ht A V t (suffix_refl _)
    obtain ⟨htail, hword⟩ := ih (fun a v u hu => ht a v u (hu.trans (suffix_cons ..)))
    have hnew : N (fragments t * V) ≤ cost K (t.length+1) * H := by
      rw [cost]
      apply hb.trans
      linarith [mul_le_mul_of_nonneg_left htail h0]
    refine ⟨hnew, ?_⟩
    intro z hz
    rw [correction] at hz
    rw [length_cons]
    rcases mem_cons.mp hz with rfl | hm
    · exact hc.trans ((mul_le_mul_of_nonneg_left hnew h0).trans_eq (mul_assoc _ _ _).symm)
    rcases mem_cons.mp hm with rfl | hm'
    · apply htail.trans
      have hstep := (cost_step hk t.length).trans
        (le_mul_of_one_le_left (cost_nn hk (t.length+1)) hk)
      exact mul_le_mul_of_nonneg_right hstep hh
    · exact (hword _ hm').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cost_step hk _) h0) hh)

end
end HaefligerThurston.Factor.Word
