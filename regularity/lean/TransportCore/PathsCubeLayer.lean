import TransportCore.PathsCubeGradient
import Mathlib.Data.Int.Interval

/-!
# Signed integer layers

At each fixed height every top cell occurs at most once. For each
facet the sum of absolute multiplicities, taken over all heights
before forgetting them, equals the absolute net jump.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement
open scoped Classical

variable {n M B : ℕ} {u : Grid n ℤ}

def heights (B : ℕ) := Finset.Ico (-(B:ℤ)) (B:ℤ)
def digit (t w : ℤ) := (if t < w then 1 else 0 : ℤ) - (if t < 0 then 1 else 0)
lemma digit_zero (t : ℤ) : digit t 0 = 0 := sub_self _
lemma digit_small (t w : ℤ) : (digit t w).natAbs ≤ 1 := by
  unfold digit;split_ifs <;> decide
lemma digit_mono (t : ℤ) : Monotone (digit t) := by
  intro x y e
  unfold digit; split_ifs <;> omega

lemma heights_card (B : ℕ) : (heights B).card = 2*B := by
  rw [heights,Int.card_Ico];omega

lemma threshold (w : ℤ) (h : w.natAbs ≤ B) :
    (∑ t ∈ heights B, if t < w then (1:ℤ) else 0) = w+B := by
  have e : (heights B).filter (· < w) = Finset.Ico (-(B:ℤ)) w := by
    ext t
    simp only [heights,Finset.mem_filter,Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter,e,Finset.sum_const,nsmul_eq_mul,mul_one,Int.card_Ico]
  omega

lemma sum_digit (w : ℤ) (h : w.natAbs ≤ B) :
    ∑ t ∈ heights B, digit t w = w := by
  unfold digit
  rw [Finset.sum_sub_distrib,threshold w h,threshold 0 (by simp)]
  omega

def layer (t : ℤ) (u : Grid n ℤ) := Finsupp.mapRange (digit t) (digit_zero t) u

lemma layer_eval (t : ℤ) (u : Grid n ℤ) (c : Cell n) : layer t u c = digit t (u c) := rfl

lemma layer_small (t : ℤ) (u : Grid n ℤ) (c : Cell n) : (layer t u c).natAbs ≤ 1 :=
  digit_small _ _

lemma layers (h : ∀ c, (u c).natAbs ≤ B) : ∑ t ∈ heights B, layer t u = u := by
  ext c
  rw [Finsupp.finsetSum_apply]
  exact sum_digit _ (h c)

lemma sum_faces (h : ∀ c, (u c).natAbs ≤ B) (c : Cell n) :
    ∑ t ∈ heights B, (diff 0 n (layer t u)) c = diff 0 n u c := by
  rw [← Finsupp.finsetSum_apply,← map_sum,layers h]

lemma same_sign (e : u ∈ Box n n M ℤ) (c : Cell n) :
    (∀ t, 0 ≤ (diff 0 n (layer t u)) c) ∨ (∀ t, (diff 0 n (layer t u)) c ≤ 0) := by
  obtain ⟨a,b,k⟩ := gradient e c
  rcases le_total a b with h|h
  · exact Or.inr fun t => by
      rw [layer,k];exact sub_nonpos.mpr (digit_mono t h)
  · exact Or.inl fun t => by
      rw [layer,k];exact sub_nonneg.mpr (digit_mono t h)

theorem jumps (e : u ∈ Box n n M ℤ) (h : ∀ c, (u c).natAbs ≤ B) (c : Cell n) :
    ∑ t ∈ heights B, ((diff 0 n (layer t u)) c).natAbs = (diff 0 n u c).natAbs := by
  apply (Nat.cast_injective (R:=ℤ))
  rw [Nat.cast_sum,Int.natCast_natAbs,← sum_faces h c]
  simp only [Int.natCast_natAbs]
  rcases same_sign e c with v|v
  · rw [abs_of_nonneg (Finset.sum_nonneg (fun t _ => v t))]
    exact Finset.sum_congr rfl fun t _ => abs_of_nonneg (v t)
  · rw [abs_of_nonpos (Finset.sum_nonpos (fun t _ => v t)),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => abs_of_nonpos (v t)

end FiniteOrderTools.Paths.Cube
