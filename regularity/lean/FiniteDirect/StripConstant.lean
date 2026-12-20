import FiniteDirect.StripBasic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Positive-degree cycles of constant simplices

Degenerate generators occur in unnormalized chains. Sending each
simplex to the constant simplex one degree higher gives a homotopy
contracting the constant map in all positive degrees.
-/
noncomputable section
namespace FiniteOrderTools.Strip
open Finsupp

variable {X Y : Obj} {n : ℕ}

namespace Map

def raise (X : Obj) (b : Y.simplex 0) (n : ℕ) : X.Ch n →ₗ[ℤ] Y.Ch (n+1) :=
  linearCombination ℤ fun _ => Y.gen (Y.base b (n+1))

lemma raise_gen (b : Y.simplex 0) (x : X.simplex n) :
    raise X b n (X.gen x) = Y.gen (Y.base b (n+1)) := by
  rw [Obj.gen,raise,linearCombination_single,one_smul]

lemma raise_d_gen (b : Y.simplex 0) (x : X.simplex (n+1)) :
    Y.d (n+1) (raise X b (n+1) (X.gen x)) + raise X b n (X.d n (X.gen x)) =
      (constant X b).push (n+1) (X.gen x) := by
  rw [raise_gen,Obj.d_gen,Obj.d_gen,push_gen,Fin.sum_univ_succ]
  simp only [Obj.face,Obj.pull_base,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,
    pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,map_sum,map_zsmul,raise_gen,
    constant]
  rw [add_assoc,neg_add_cancel,add_zero]

lemma raise_d (b : Y.simplex 0) (z : X.Ch (n+1)) :
    Y.d (n+1) (raise X b (n+1) z) + raise X b n (X.d n z) =
      (constant X b).push (n+1) z := by
  have e := Obj.on_support ((Y.d (n+1)).comp (raise X b (n+1)) +
    (raise X b n).comp (X.d n)) ((constant X b).push (n+1)) z
  simp only [LinearMap.add_apply,LinearMap.comp_apply] at e
  exact e fun x _ => raise_d_gen b x

theorem constant_cycle (b : Y.simplex 0) {z : X.Ch (n+1)} (h : X.d n z = 0) :
    ∃ w : Y.Ch (n+2), Y.d (n+1) w = (constant X b).push (n+1) z := by
  exact ⟨raise X b (n+1) z,by simpa only [h,map_zero,add_zero] using raise_d b z⟩

end Map

lemma Acyclic.of_subsingleton (N : ℕ) (b : X.simplex 0)
    (h : ∀ k, Subsingleton (X.simplex k)) : Acyclic X N := by
  intro p _ z hz
  obtain ⟨w,e⟩ := Map.constant_cycle b hz
  refine ⟨w,e.trans ?_⟩
  have a := Obj.on_support ((Map.constant X b).push (p+1)) LinearMap.id z
  simp only [LinearMap.id_apply,Map.push_gen] at a
  exact a fun x _ => congrArg X.gen ((h _).elim _ _)

end FiniteOrderTools.Strip
