import HigherRealJets

/-! Precision-independent nested exponents for the universal bar induction.
The same choice works at all arities and all positive chain degrees through
the dimension. -/
noncomputable section
namespace HaefligerThurston.Width
open WeightedCE Sharp

def upper (N d : ℕ) := N+d-1

variable (R : Type) [Fintype R] [DecidableEq R] {q : ℕ}
    (s : Fin (q+1) → ℝ) (hs : ∀ i, 0 ≤ s i)
    (lt : ∀ i : Fin q, s i.castSucc < s i.succ)

structure Stages where
  d : Fin (q+1) → ℕ
  last : d (Fin.last q) = 1
  pos : ∀ i, 1 ≤ d i
  down : Antitone d
  caps : ∀ (N : ℕ) (i : Fin q), upper N (d i.succ) ≤ upper N (d i.castSucc)
  vanishes : ∀ (N : ℕ), d 0 < N → ∀ (J : Type) (i : Fin q) (k : ℕ),
    1 ≤ k → k ≤ Fintype.card R →
    Kills (projected ((system R).inclusion J (hs i.castSucc) (lt i))
      (down (Fin.castSucc_le_succ i)) (caps N i)) k

namespace Stages
variable {R s hs lt}

lemma top (D : Stages R s hs lt) (N : ℕ) :
    upper N (D.d (Fin.last q)) = N := by rw [D.last,upper];omega

lemma contains (D : Stages R s hs lt) {N : ℕ} (h : D.d 0 < N) (i : Fin (q+1)) :
    D.d i ≤ D.d 0 ∧ D.d 0 < upper N (D.d i) := by
  have hp := D.pos i
  exact ⟨D.down (Fin.zero_le i),by unfold upper;omega⟩

end Stages

theorem stages_exist : Nonempty (Stages R s hs lt) := by
  choose c hc e using fun i : Fin q => weighted_vanishing R (hs i.castSucc) (lt i)
  let K := Finset.univ.sup c
  have hcK (i : Fin q) : c i ≤ K := Finset.le_sup (f:=c) (Finset.mem_univ i)
  let d := fun i : Fin (q+1) => (K+1)^(q-i.val)
  have down : Antitone d := by
    intro i j hij
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (show i.val ≤ j.val from hij) q)
  have pos (i : Fin (q+1)) : 1 ≤ d i := Nat.one_le_pow _ _ (by omega)
  have caps (N : ℕ) (i : Fin q) : upper N (d i.succ) ≤ upper N (d i.castSucc) := by
    have he := down (Fin.castSucc_le_succ i)
    unfold upper
    omega
  refine ⟨⟨d,by simp [d],pos,down,caps,?_⟩⟩
  intro N hN J i k hk hk'
  have step : d i.castSucc = (K+1)*d i.succ := by
    unfold d
    rw [Fin.val_castSucc,Fin.val_succ,show q-i.val=q-(i.val+1)+1 by omega,pow_succ']
  have hsize : (c i+1)*d i.succ ≤ d i.castSucc := by
    rw [step]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (hcK i) _)
  have bound : upper N (d i.succ) + c i*d i.succ ≤ upper N (d i.castSucc) := by
    have hp := pos i.succ
    rw [add_mul,one_mul] at hsize
    unfold upper
    omega
  have hu : 1 ≤ upper N (d i.succ) := by
    have hp := pos i.succ
    unfold upper
    omega
  exact e i J _ _ _ _ k (pos i.succ) hsize hk hk' hu (Or.inr bound) _ _

def supportLevel (q : ℕ) (i : Fin (q+1)) : ℝ := ((i.val:ℝ)+1)/((q:ℝ)+1)

lemma levels_pos (q : ℕ) (i : Fin (q+1)) : 0 < supportLevel q i := by
  unfold supportLevel
  positivity

lemma levels_upper (q : ℕ) (i : Fin (q+1)) : supportLevel q i ≤ 1 := by
  apply (div_le_one (by positivity : (0:ℝ)<q+1)).mpr
  exact_mod_cast (show i.val+1≤q+1 by omega)

lemma levels_inc (q : ℕ) (i : Fin q) :
    supportLevel q i.castSucc < supportLevel q i.succ := by
  apply div_lt_div_of_pos_right _ (by positivity : (0:ℝ)<q+1)
  simp

theorem universal_stages (q : ℕ) :
    Nonempty (Stages R (supportLevel q) (fun i => (levels_pos q i).le) (levels_inc q)) :=
  stages_exist R _ _ _

end HaefligerThurston.Width
