import Orbit.GAffine
import Orbit.GCancel
import Disproof.GMany

/-! # The signed sum of affine staircase simplices is a cycle

Two neighboring coordinates pair the internal faces. The two outside
faces agree after a cyclic shift of the order and a common right factor.
-/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools.Strip Equiv

variable {d : Shape}

/-- Keep the actual degree in statements with a variable number of colors. -/
def Closed (X : Obj) : ∀ k, X.Ch k → Prop
  | 0, _ => True
  | k+1, z => X.d k z = 0

def Many (X : Obj) (k : ℕ) : Prop :=
  ∃ z : (ℕ → Bool) → X.Ch k, (∀ b, Closed X k (z b)) ∧
    ∀ (l : ℕ) (t : Fin l → (ℕ → Bool)), Function.Injective t →
      ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
        ∀ w : X.Ch (k+1), X.d k w ≠ ∑ j, a j • z (t j)

theorem Many.pred {X : Obj} {k : ℕ} (h : Many X k) (hk : 0 < k) :
    HTNegative.Reverse.ManyCycles X (k-1) := by
  cases k with
  | zero => omega
  | succ k => exact h

theorem closed_push {X Y : Obj} {k : ℕ} (f : Map X Y) {z : X.Ch k} (h : Closed X k z) :
    Closed Y k (f.push k z) := by
  cases k with
  | zero => trivial
  | succ k =>
    rw [Closed] at h ⊢
    rw [Map.d_push,h,map_zero]

def stair {k : ℕ} (t : Perm (Fin k) → J d k) : (joint d).Ch k :=
  ∑ σ, (Perm.sign σ : ℤ) • (joint d).gen (t σ)

theorem stair_cycle {k : ℕ} [NeZero k] {w : Perm (Fin k) → Fin (k+1) → D d}
    {t : Perm (Fin k) → J d k} (ht : ∀ σ, Affine (w σ) (t σ))
    (ends : ∀ σ, ∃ a : D d, ∀ i : Fin k, w (σ * finRotate k) i.castSucc = w σ i.succ * a)
    (inside : ∀ σ (j : Fin (k+1)) (a : 0 < j.val) (b : j.val < k) (i : Fin k),
      w σ (j.succAbove i) =
        w (σ * swap (⟨j.val-1,by omega⟩ : Fin k) ⟨j.val,b⟩) (j.succAbove i)) :
    Closed (joint d) k (stair t) := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    have eq (σ : Perm (Fin (k+1))) := (joint d).d_gen (k := k) (t σ)
    simp only [Closed,stair,map_sum,map_zsmul,eq]
    apply cancel (fun σ (j : Fin (k+2)) => (joint d).gen ((joint d).face j (t σ)))
    · intro σ
      obtain ⟨a,ha⟩ := ends σ
      apply congrArg (joint d).gen
      symm
      apply ((ht (σ * finRotate _)).pull (Fin.last _).succAbove).eq_of_right
        ((ht σ).pull (0 : Fin (k+2)).succAbove) a
      intro i
      simpa only [Function.comp_apply,Fin.succAbove_zero,Fin.succAbove_last] using ha i
    · intro σ j a b
      apply congrArg (joint d).gen
      apply ((ht σ).pull j.succAbove).eq_of_right ((ht _).pull j.succAbove) 1
      intro i
      rw [mul_one]
      exact inside σ j a b i

end HTOrbit.G
