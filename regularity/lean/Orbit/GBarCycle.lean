import Orbit.MBar
import Orbit.GCancel

/-! The alternating bar chain of commuting elements is an integral cycle. -/
namespace HTOrbit.G
open Equiv

theorem bd_torus {G : Type} [Mul G] {p : ℕ} (f : Fin (p+1) → G)
    (h : ∀ i j, f i * f j = f j * f i) :
    ∑ σ : Perm (Fin (p+1)), (Perm.sign σ : ℤ) • M.bd (f ∘ σ) = 0 := by
  refine cancel (p := p+1) (fun σ j => Finsupp.single (M.face j (f ∘ σ)) (1 : ℤ)) ?_ ?_
  · intro σ
    apply congrArg (fun a : Fin p → G => Finsupp.single a (1 : ℤ))
    funext i
    have rot : finRotate (p+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [M.face, Fin.val_zero, Fin.val_last, Nat.zero_le, ↓reduceIte,
      show ¬ p+1 ≤ i.val by omega, show ¬ p+1 = i.val+1 by omega,
      Function.comp_apply, Perm.mul_apply, rot]
  · intro σ j a b
    apply congrArg (fun v : Fin p → G => Finsupp.single v (1 : ℤ))
    funext i
    simp only [M.face, Function.comp_apply, Perm.mul_apply]
    by_cases hj : j.val ≤ i.val
    · rw [ite_eq_left hj,ite_eq_left hj,swap_apply_of_ne_of_ne
        (fun e => (show i.val+1 ≠ j.val-1 by omega) (congrArg Fin.val e))
        (fun e => (show i.val+1 ≠ j.val by omega) (congrArg Fin.val e))]
    rw [ite_eq_right hj,ite_eq_right hj]
    by_cases he : j.val = i.val+1
    · have left : (⟨j.val-1,by omega⟩ : Fin (p+1)) = i.castSucc :=
        Fin.ext (show j.val-1 = i.val by omega)
      have right : (⟨j.val,b⟩ : Fin (p+1)) = i.succ := Fin.ext he
      rw [ite_eq_left he,ite_eq_left he,left,right,swap_apply_left,swap_apply_right]
      exact h _ _
    rw [ite_eq_right he,ite_eq_right he,swap_apply_of_ne_of_ne
      (fun e => (show i.val ≠ j.val-1 by omega) (congrArg Fin.val e))
      (fun e => (show i.val ≠ j.val by omega) (congrArg Fin.val e))]

end HTOrbit.G
