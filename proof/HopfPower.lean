import HopfConjugate
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Finite word-length filtration and the Euler operator
-/

noncomputable section
namespace HaefligerThurston.Hopf.Dynkin
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℚ A]
  {x y z w : A} {n m k : ℕ}


def letter (x y : A) (b : Bool) := if b then y else x
def word (x y : A) (l : List Bool) := (l.map (letter x y)).prod
def depth (x y : A) (n : ℕ) : Submodule ℚ A :=
  Submodule.span ℚ {z | ∃ l : List Bool, n ≤ l.length ∧ word x y l = z}

lemma depth_word (x y : A) {l : List Bool} (h : n ≤ l.length) : word x y l ∈ depth x y n :=
  Submodule.subset_span ⟨l,h,rfl⟩

lemma depth_anti (h : k ≤ n) : depth x y n ≤ depth x y k := by
  refine Submodule.span_mono ?_
  rintro _ ⟨l,hl,rfl⟩
  exact ⟨l,h.trans hl,rfl⟩

lemma left_mem (x y : A) : x ∈ depth x y 1 := by
  simpa [word,letter] using depth_word x y (n:=1) (l:=[false]) le_rfl

lemma right_mem (x y : A) : y ∈ depth x y 1 := by
  simpa [word,letter] using depth_word x y (n:=1) (l:=[true]) le_rfl

lemma depth_mul (hz : z ∈ depth x y m) (hw : w ∈ depth x y k) :
    z*w ∈ depth x y (m+k) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,hl,rfl⟩ := hz
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨t,ht,rfl⟩ := hw
      have u : word x y (l++t) = word x y l * word x y t := by simp [word]
      rw [←u]
      exact depth_word _ _ (by rw [List.length_append]; omega)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul _ _ _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul _ _ _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

lemma depth_lie (hz : z ∈ depth x y m) (hw : w ∈ depth x y k) :
    ⁅z,w⁆ ∈ depth x y (m+k) := by
  rw [Ring.lie_def]
  exact Submodule.sub_mem _ (depth_mul hz hw)
    (depth_anti (by omega : m+k ≤ k+m) (depth_mul hw hz))

lemma depth_pow (hz : z ∈ depth x y 1) (k : ℕ) : z^k ∈ depth x y k := by
  induction k with
  | zero => rw [pow_zero]; exact depth_word x y (l:=[]) le_rfl
  | succ k ih => rw [_root_.pow_succ]; exact depth_mul ih hz

lemma depth_iter (hz : z ∈ depth x y 1) (hw : w ∈ depth x y 1) (i : ℕ) :
    iter z w i ∈ depth x y 1 := by
  induction i with
  | zero => exact hw
  | succ i ih => exact depth_anti (by decide : 1 ≤ 1+1) (depth_lie hz ih)

lemma depth_tail (hz : z ∈ depth x y 1) (hw : w ∈ depth x y 1) (r m : ℕ) :
    tail r m z w ∈ depth x y 1 :=
  Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (depth_iter hz hw _))

lemma depth_iter_diff {z' w' : A} (hz : z ∈ depth x y 1) (hz' : z' ∈ depth x y 1)
    (hw : w ∈ depth x y 1)
    (e : z-z' ∈ depth x y k) (h : w-w' ∈ depth x y k) (i : ℕ) :
    iter z w (i+1) - iter z' w' (i+1) ∈ depth x y (k+1) := by
  induction i with
  | zero =>
    have a := depth_lie e hw
    have b := depth_anti (by omega : k+1 ≤ 1+k) (depth_lie hz' h)
    have c := Submodule.add_mem _ a b
    rw [sub_lie,lie_sub,sub_add_sub_cancel] at c
    exact c
  | succ i ih =>
    have a := depth_lie e (depth_iter hz hw (i+1))
    have b := depth_anti (by omega : k+1 ≤ 1+(k+1)) (depth_lie hz' ih)
    have c := Submodule.add_mem _ a b
    rw [sub_lie,lie_sub,sub_add_sub_cancel] at c
    exact c

lemma depth_tail_diff {z' w' : A} (hz : z ∈ depth x y 1) (hz' : z' ∈ depth x y 1)
    (hw : w ∈ depth x y 1)
    (e : z-z' ∈ depth x y k) (h : w-w' ∈ depth x y k) (r m : ℕ) :
    tail r m z w - tail r m z' w' ∈ depth x y (k+1) := by
  rw [tail,tail,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (depth_iter_diff hz hz' hw e h i)

structure Euler (x y : A) (n : ℕ) where
  D : Module.End ℚ A
  deriv : Leibniz D
  first : D x = x
  second : D y = y
  vanishes : ∀ l : List Bool, n ≤ l.length → word x y l = 0
  injective : ∀ z ∈ depth x y 1, D z = 0 → z = 0

namespace Euler
variable (E : Euler x y n)

include E in
lemma ends (hz : z ∈ depth x y n) : z = 0 := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,rfl⟩ := h
    exact E.vanishes _ hl
  | zero => rfl
  | add _ _ _ _ h1 h2 => rw [h1,h2,zero_add]
  | smul _ _ _ h => rw [h,smul_zero]

include E in
lemma nil (hz : z ∈ depth x y 1) : z^n = 0 := E.ends (depth_pow hz _)

lemma homogeneous (l : List Bool) :
    E.D (word x y l) = (l.length:ℚ) • word x y l := by
  induction l with
  | nil => simp [word,E.deriv.one]
  | cons b l ih =>
    have e : E.D (letter x y b) = letter x y b := by cases b <;> simp [letter,E.first,E.second]
    have a : word x y (b::l) = letter x y b * word x y l := rfl
    rw [a,E.deriv _ _, e,ih,mul_smul_comm,List.length_cons,Nat.cast_succ,add_smul,
      one_smul,add_comm]

lemma preserves (hz : z ∈ depth x y k) : E.D z ∈ depth x y k := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,rfl⟩ := h
    rw [E.homogeneous]
    exact Submodule.smul_mem _ _ (depth_word _ _ hl)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

lemma reflects (hz : z ∈ depth x y 1) (hk : 1 ≤ k) (hd : E.D z ∈ depth x y k) :
    z ∈ depth x y k := by
  have le : depth x y k ≤ (depth x y k).map E.D := by
    rw [depth, Submodule.span_le]
    rintro _ ⟨l,hl,rfl⟩
    refine Submodule.mem_map.mpr ⟨_,Submodule.smul_mem _ ((l.length:ℚ)⁻¹)
      (depth_word x y hl), ?_⟩
    rw [map_smul, E.homogeneous, inv_smul_smul₀ (by exact_mod_cast
      (show l.length ≠ 0 by omega))]
  obtain ⟨u,hu,he⟩ := le hd
  have h := E.injective (z-u) (Submodule.sub_mem _ hz (depth_anti hk hu))
    (by rw [map_sub,he,sub_self])
  exact (sub_eq_zero.mp h).symm ▸ hu

end Euler
end HaefligerThurston.Hopf.Dynkin
