import FirstOrder.RRows
import FirstOrder.RTime
import FirstOrder.RGather
import FirstOrder.RHorizontal
import FirstOrder.MProject

/-! Reading the augmented positional boundary as a horizontal matrix equation. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools.Paths.Pos

variable {n p : ℕ} {I : Type}

theorem start_eval (z : (X n I).complex.cycles p) :
    (slots n I Key).eval ((root n I origin).linear z.val) = start z.val := by
  funext a
  by_cases h : a = origin
  · subst a
    rw [eval_root, start, ite_eq_left rfl]
  rw [eval_root_ne origin (show z.val ∈ (X n I).grade p from z.property.1) h, start,
    ite_eq_right h]

theorem equation {y : Fam (X n I).A} {r d : ℕ} {m : ℕ → ℕ}
    {z : (X n I).A} (hy : (Time.stage n I p).Mixed (p+1) r d m y)
    (h : (Time.stage n I p).boundary y = Stage.seed (Time.V 0 z))
    {D : Horizontal Key} (hd : D.deg = Key.deg) (hr : D.row = row y) (j : ℕ) :
    D.gather (level y (j+1)) + (-1 : ℤ)^j • (slots n I Key).Q.d (level y j) =
    if j = 0 then start z else 0 := by
  apply rows hd _ j
  intro a
  rw [gather_entry D hr a, ← stage_entry hy a, h, seed_entry]
  rfl

end HTFirst.R
