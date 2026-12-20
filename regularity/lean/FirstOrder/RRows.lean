import FirstOrder.RData
import FirstOrder.MSlots

/-! Recover each homogeneous horizontal row of a positioned chain equation.
The target at horizontal degree zero has one prescribed nonzero slot. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools Assembly

variable {G : Type} [AddCommGroup G] {D : Horizontal Key} {y : Fam G}

theorem level_homogeneous (hdeg : D.deg = Key.deg) (j : ℕ) (a : Key)
    (ha : D.deg a ≠ j) : level y j a = 0 := by
  rw [hdeg] at ha
  exact ite_eq_right ha

theorem gather_level (hdeg : D.deg = Key.deg) (y : Fam G) (j : ℕ) (a : Key) :
    D.gather (level y (j+1)) a =
      if a.deg = j then D.gather (entry y) a else 0 := by
  classical
  rw [Horizontal.gather_apply, Horizontal.gather_apply]
  by_cases h : a.deg = j
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : D.row b a = 0
    · rw [e,zero_smul,zero_smul]
    have step := D.step b a e
    rw [hdeg,h] at step
    rw [level,ite_eq_left step]
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases e : D.row b a = 0
  · rw [e,zero_smul]
  have step := D.step b a e
  rw [hdeg] at step
  have hb : b.deg ≠ j+1 := by omega
  rw [level,ite_eq_right hb,smul_zero]

variable {n : ℕ} {I : Type}

abbrev L (n : ℕ) (I : Type) (_ : ℕ) := slots n I Key

theorem lower {p : ℕ} [Countable I] (low : Lower n p) :
    Layout.Lower (L n I) p := by
  intro r hr _
  exact low (I × Key) (p+1-r) (by omega)

def start (z : (X n I).A) (a : Key) := if a = origin then z else 0

theorem rows {y : Fam (X n I).A} {z : (X n I).A} (hdeg : D.deg = Key.deg)
    (h : ∀ a : Key, D.gather (entry y) a +
      (-1 : ℤ)^a.deg • (X n I).d (entry y a) = start z a)
    (j : ℕ) :
    D.gather (level y (j+1)) + (-1 : ℤ)^j • (slots n I Key).Q.d (level y j) =
    if j = 0 then start z else 0 := by
  funext a
  rw [Pi.add_apply, Pi.smul_apply, gather_level hdeg]
  change _ + _ • (X n I).d (level y j a) = _
  by_cases ha : a.deg = j
  · rw [ite_eq_left ha, level, ite_eq_left ha, ← ha, h a]
    by_cases e : a = origin
    · subst a
      rw [ite_eq_left (show origin.deg = 0 by rfl)]
    by_cases ej : a.deg = 0
    · rw [ite_eq_left ej]
    rw [ite_eq_right ej, Pi.zero_apply, start, ite_eq_right e]
  rw [ite_eq_right ha, level, ite_eq_right ha, map_zero, smul_zero, add_zero]
  by_cases ej : j = 0
  · have e : a ≠ origin := by
      intro h
      subst a
      exact ha ej.symm
    rw [ite_eq_left ej, start, ite_eq_right e]
  rw [ite_eq_right ej]
  rfl

end HTFirst.R
