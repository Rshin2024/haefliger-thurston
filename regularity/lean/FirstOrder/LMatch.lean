import FirstOrder.LAction
import FirstOrder.APlace

noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter
open scoped ContDiff
variable {n : ℕ} {I J T T' : Type}

structure Match (B : Actor n I) (L : A.Place n I T) (L' : A.Place n I T')
    (h : I × T → Option J) (h' : I × T' → Option J) (Q : J → ℝ) : Prop where
  size : ∀ i t u, h (i,t) = some u → Q u ≤ L.P (i,t)
  size' : ∀ i t u, h' (i,t) = some u → Q u ≤ L'.P (i,t)
  forward : ∀ i t u, L.active i t → h (i,t) = some u →
    ∃ t', L'.active i t' ∧ h' (i,t') = some u ∧
      ∀ y : E n, ‖y‖ ≤ Q u →
        B.toPerm i (L.c i t + L.l i t • y) = L'.c i t' + L'.l i t' • y
  backward : ∀ i t' u, L'.active i t' → h' (i,t') = some u →
    ∃ t, L.active i t ∧ h (i,t) = some u ∧
      ∀ y : E n, ‖y‖ ≤ Q u →
        B.toPerm i (L.c i t + L.l i t • y) = L'.c i t' + L'.l i t' • y

def Actor.id (n : ℕ) (I : Type) : Actor n I where
  path _ _ := 1
  start _ := rfl
  support _ := ⟨0,fun _ _ _ => rfl⟩
  smooth _ := contDiff_snd
  back _ := contDiff_snd
  small ε he := Eventually.of_forall fun _ _ =>
    have h : Near (_root_.id : E n → E n) ε := by
      intro x
      rw [fderiv_id,sub_self,norm_zero]
      exact he.le
    ⟨h,h⟩

end HTFirst.Local
