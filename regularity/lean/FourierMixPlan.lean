import FourierMixInput
/-!
# Resolution-independent depth and width choices for the local calculus

The sequence of permissible word lengths and levels is computed before
choosing H, the old alphabet, the time or the numerical allowances.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Center Center.StageData

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {z : Profile} {P : Wall.Price}

def row (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) :=
  rowCost (uniformCost ι n (p+1)) (p+1)

def hom (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) := homCost ι n (p+1)

def feed (ι : Type) [Fintype ι] [DecidableEq ι] (n p k K : ℕ) :=
  next ι n k K + 1 + p

def result (ι : Type) [Fintype ι] [DecidableEq ι] (n p k K : ℕ) :=
  feed ι n p k K + row ι n p + hom ι n p

def sequence (ι : Type) [Fintype ι] [DecidableEq ι] (n p j L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (j,L+1)
  | i+1 =>
    let t := sequence ι n p j L i
    let r := result ι n p t.1 t.2
    (r+2,(2^r+2)*t.2)

lemma start_le (ι : Type) [Fintype ι] [DecidableEq ι] (n p k K : ℕ) : k ≤ feed ι n p k K :=
  (origin_le ι n k K).trans (by unfold feed;omega)

lemma result_le (ι : Type) [Fintype ι] [DecidableEq ι] (n p k K : ℕ) :
    k ≤ result ι n p k K :=
  (start_le ι n p k K).trans (by unfold result;omega)

def program (ι : Type) [Fintype ι] [DecidableEq ι] (n p j L : ℕ) : Profile where
  level i := (sequence ι n p j L i).1
  len i := (sequence ι n p j L i).2
  step i := by
    simp only [sequence]
    exact (Nat.succ_le_succ (result_le ..)).trans (Nat.le_succ _)
  double i := by
    simp only [sequence]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  one i := by
    induction i with
    | zero => exact Nat.succ_pos _
    | succ i ih =>
      simp only [sequence]
      exact one_le_mul_of_one_le_of_one_le (Nat.succ_pos _) ih

structure Recipe (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Profile) : Prop where
  level : ∀ i, result ι n p (z.level i) (z.len i)+2 ≤ z.level (i+1)
  len : ∀ i, 2^result ι n p (z.level i) (z.len i)*z.len i ≤ z.len (i+1)

lemma recipe (ι : Type) [Fintype ι] [DecidableEq ι] (n p j L : ℕ) :
    Recipe ι n p (program ι n p j L) where
  level _ := le_rfl
  len _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

def bill (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Profile) (D : ℕ) :=
  z.level D + p + row ι n p + hom ι n p

def reserved (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Profile) (D M : ℕ) :=
  Wall.Tuples.allowance M (bill ι n p z D)

structure Permit (s : Schedule ι H n) (U : Set (Lifts ι)) (z : Profile)
    (P : Wall.Price) (D p : ℕ) : Prop where
  guard : Guard s U z P D
  code : Recipe ι n p z
  vacant : s.sym = ∅
  live : s.Live (z.level D)
  cover : ∃ (t : Bootstrap.Parameters) (X : Bootstrap.Tower t) (i : ℕ),
    Account X i U (z.len D) ∧ Mesh X i s
  fit : room ι n (z.level D)*s.h ≤ H.val
  cash : reserved ι n p z D ⌈H.val⌉₊ ≤ P.w 0

namespace Permit
variable (u : Permit s U z P D p)

lemma budget (u : Permit s U z P D p) (a : k ≤ bill ι n p z D) (i : ℕ) :
    Wall.Tuples.allowance ⌈H.val⌉₊ k ≤ P.w i :=
  ((pricing ⌈H.val⌉₊).mono a).trans (u.cash.trans (P.mono (Nat.zero_le _)))

lemma room_at (u : Permit s U z P D p) (e : i ≤ D) :
    room ι n (z.level i)*s.h ≤ H.val := by
  apply le_trans _ u.fit
  have hf : 0 ≤ factor ι := by unfold factor;positivity
  have hn : (1:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤n+2)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (z.inc e)) hf) (zero_le_one.trans s.limits.inner)

lemma live_at (u : Permit s U z P D p) (e : i+1 ≤ D)
    (a : k ≤ result ι n p (z.level i) (z.len i)) : s.Live (k+1) :=
  s.live_mono (by have := u.code.level i;have := z.inc e;omega) u.live

end Permit
end HaefligerThurston.Fourier.Tower.Mix
