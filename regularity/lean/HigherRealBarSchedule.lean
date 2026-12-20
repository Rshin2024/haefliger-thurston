import HigherRealBarLadder

/-! A single choice of the input exponent works for all requested
precisions. Only the upper cutoffs and the common BCH truncation vary. -/

noncomputable section
namespace HaefligerThurston.Width
open Evaluation.Slots.Arity Evaluation.Slots.Arity.Precision
open IntegralBar

abbrev Schedule (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) :=
  Stages ι (supportLevel q) (fun i => (levels_pos q i).le) (levels_inc q)

namespace Schedule
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} (S : Schedule ι q)

def loc (q n : ℕ) : Fin (q+1) := ⟨min q n,by omega⟩
def radius (q n : ℕ) := ((n:ℝ)+1)/((q:ℝ)+1)

lemma radius_increases (q n : ℕ) : radius q n < radius q (n+1) := by
  apply div_lt_div_of_pos_right _ (by positivity : (0:ℝ)<q+1)
  simp

lemma radius_base (q n : ℕ) : radius q 0 ≤ radius q n := by
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ q+1)
  simp

def precision (N : ℕ) : Precision where
  base := radius q 0
  pos := by unfold radius; positivity
  d := S.d 0
  positive := S.pos 0
  H := upper N (S.d 0)

def level (N i : ℕ) : (S.precision N).Level where
  s := radius q i
  a := S.d (loc q i)
  N := upper N (S.d (loc q i))
  inside := radius_base q i
  positive := S.pos _
  low := S.down (Fin.zero_le _)
  high := by
    change upper N _ ≤ upper N (S.d 0)
    have h := S.down (Fin.zero_le (loc q i))
    unfold upper
    omega

lemma down_nat (i : ℕ) : S.d (loc q (i+1)) ≤ S.d (loc q i) := by
  apply S.down
  change min q i ≤ min q (i+1)
  omega

def ladder (N : ℕ) : Ladder (S.precision N) where
  level := S.level N
  next i := by
    refine ⟨radius_increases q i,S.down_nat i,?_⟩
    change upper N (S.d (loc q (i+1))) ≤ upper N (S.d (loc q i))
    have h := S.down_nat i
    unfold upper
    omega

lemma last (N : ℕ) : (S.level N q).N = N := by
  change upper N (S.d (loc q q)) = _
  rw [show loc q q = Fin.last q from Fin.ext (min_self _)]
  exact S.top N

lemma ce_zero {N : ℕ} (hN : S.d 0 < N) (hq : q ≤ Fintype.card ι) :
    (S.ladder N).CEZero ι q := by
  intro i hi
  let j : Fin q := ⟨i,hi⟩
  have e₁ : loc q i = j.castSucc := Fin.ext (min_eq_right hi.le)
  have e₂ : loc q (i+1) = j.succ := Fin.ext (min_eq_right hi)
  have h := S.vanishes N hN (Fin (i+1) × ι) j (i+1) (by omega) (by omega)
  have move (a b : Fin (q+1)) (ha : a = j.castSucc) (hb : b = j.succ)
      (hba : S.d b ≤ S.d a) (cap : upper N (S.d b) ≤ upper N (S.d a)) :
      WeightedCE.Kills (Sharp.projected ((system ι).inclusion (Fin (i+1) × ι)
        (levels_pos q j.castSucc).le (levels_inc q j)) hba cap) (i+1) := by
    subst a;subst b;exact h
  exact move _ _ e₁ e₂ (S.down_nat i) ((S.ladder N).next i).upper

theorem templates {N : ℕ} (hN : S.d 0 < N) (hq : q ≤ Fintype.card ι)
    (B : (S.ladder N).Bridge ι q) :
    ∃ T : ((S.ladder N).tower ι).Sequence, T 0 = 0 ∧
      ∀ n < q, ((S.ladder N).tower ι).Equation T n := by
  obtain ⟨T,h0,h,_⟩ := Ladder.formulas B (S.ce_zero hN hq)
  exact ⟨T,h0,h⟩

end Schedule
end HaefligerThurston.Width
