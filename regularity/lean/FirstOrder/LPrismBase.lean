import FirstOrder.LValid
import FirstOrder.LBound

/-!
# Conjugation and affine height on a C¹ transport array

The value at the target parameter acts on the left, the inverse at
the source parameter on the right. Uniform derivative control is taken
over all pairs of parameters with a single discarded finite set.
-/

noncomputable section
namespace HTFirst.Local

open FiniteTransport FiniteOrderTools Strip
open scoped ContDiff

variable {n k m : ℕ} {I : Type}

def during (A : Actor n I) (t : Δ k → ℝ) (ht : Time t) (T : Arr n I k) : Arr n I k :=
  ⟨fun i => ⟨walk A t i (T.val i),walk_valid A t ht i (T.val i)⟩,
    fun ε he => walk_bound A t T ε he⟩

def act (A : Actor n I) (T : Arr n I k) : Arr n I k :=
  during A (fun _ => 1) ⟨fun _ => 1,contDiff_const,fun _ => rfl⟩ T

theorem act_apply (A : Actor n I) (T : Arr n I k) (i : I) (a b : Δ k) (x : E n) :
    ((act A T).val i).val a b x =
      A.toPerm i ((T.val i).val a b ((A.toPerm i).symm x)) := rfl

theorem act_pull (A : Actor n I) (v : V m → V k) (T : Arr n I k) :
    act A (pull v T) = pull v (act A T) := rfl

theorem act_base (A : Actor n I) (k : ℕ) : act A (base n I k) = base n I k := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext a b x
  exact (A.toPerm i).apply_symm_apply x

def conjugate (A : Actor n I) : Strip.Map (obj n I) (obj n I) where
  app := act A
  natural := act_pull A

@[simp] theorem conjugate_app (A : Actor n I) (T : Arr n I k) :
    (conjugate A).app T = act A T := rfl

namespace Prism

def bit (b : V k → Bool) (i : V k) : Fin 2 := if b i then 0 else 1

def clock (b : V k → Bool) (s : Δ k) : ℝ :=
  (stdSimplex.map (bit b) s).val 0

theorem clock_time (b : V k → Bool) : Time (clock b) := by
  let t := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    (FunOnFinite.linearMap ℝ ℝ (bit b)).toContinuousLinearMap
  exact ⟨t,t.contDiff,fun _ => rfl⟩

theorem clock_pull (b : V k → Bool) (v : V m → V k) (s : Δ m) :
    clock b (stdSimplex.map v s) = clock (b ∘ v) s := by
  rw [clock,stdSimplex.map_comp_apply]
  rfl

theorem clock_off (s : Δ k) : clock (fun _ => false) s = 0 := by
  change FunOnFinite.linearMap ℝ ℝ (bit (fun _ => false)) s.val 0 = 0
  simp [FunOnFinite.linearMap_apply_apply,bit]

theorem clock_on (s : Δ k) : clock (fun _ => true) s = 1 := by
  change FunOnFinite.linearMap ℝ ℝ (bit (fun _ => true)) s.val 0 = 1
  simp [FunOnFinite.linearMap_apply_apply,bit,s.property.2]

end Prism
end HTFirst.Local
