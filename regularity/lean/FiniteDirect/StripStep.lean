import FiniteDirect.StripFactor
import FiniteDirect.StripHomology

/-!
# Extending a natural chain homotopy on products by one degree

Hold X fixed. In each product X × Y the pinned map retains Y and
replaces X by its constant simplex. Naturality is required only in Y.
-/
noncomputable section
namespace FiniteOrderTools.Strip.Product
open Finsupp Map

variable {X Y Z : Obj} {a : X.simplex 0} {n N : ℕ}

abbrev Operator (X : Obj) (n : ℕ) :=
  ∀ Y : Obj, (X.prod Y).Ch n →ₗ[ℤ] (X.prod Y).Ch (n+1)

def Natural (K : Operator X n) : Prop :=
  ∀ {Y Z : Obj} (f : Map Y Z) (z : (X.prod Y).Ch n),
    K Z ((along X f).push _ z) = (along X f).push _ (K Y z)

def defect (a : X.simplex 0) (K : Operator X n) (Y : Obj) :
    (X.prod Y).Ch (n+1) →ₗ[ℤ] (X.prod Y).Ch (n+1) :=
  LinearMap.id - (pin a Y).push (n+1) - (K Y).comp ((X.prod Y).d n)

lemma defect_apply (a : X.simplex 0) (K : Operator X n) (z : (X.prod Y).Ch (n+1)) :
    defect a K Y z = z - (pin a Y).push _ z - K Y ((X.prod Y).d n z) := rfl

structure Step {X : Obj} (a : X.simplex 0) (n : ℕ) where
  K : Operator X n
  natural : Natural K
  closed : ∀ Y (z : (X.prod Y).Ch (n+1)), (X.prod Y).d n (defect a K Y z) = 0

namespace Step

def start (a : X.simplex 0) (e : ∀ x, x = a) : Step a 0 where
  K _ := 0
  natural _ _ := (map_zero _).symm
  closed Y z := by
    have fix : (pin a Y).push 0 ((X.prod Y).d 0 z) = (X.prod Y).d 0 z := by
      have h := Obj.on_support ((pin a Y).push 0) LinearMap.id ((X.prod Y).d 0 z)
      simp only [Map.push_gen,LinearMap.id_apply] at h
      apply h
      intro x _
      apply congrArg (X.prod Y).gen
      exact Prod.ext ((e (X.base a 0)).trans (e x.1).symm) rfl
    rw [defect_apply,LinearMap.zero_apply,sub_zero,map_sub,d_push,fix,sub_self]

variable (S : Step a n)

lemma natural_defect (f : Map Y Z) (z : (X.prod Y).Ch (n+1)) :
    defect a S.K Z ((along X f).push _ z) = (along X f).push _ (defect a S.K Y z) := by
  rw [defect_apply,defect_apply,d_push,S.natural,pin_commute,map_sub,map_sub]

def next (L : Operator X (n+1)) (hl : Natural L)
    (h : ∀ Y z, (X.prod Y).d (n+1) (L Y z) = defect a S.K Y z) : Step a (n+1) where
  K := L
  natural := hl
  closed Y z := by
    rw [defect_apply,map_sub,map_sub,d_push,h,defect_apply,Obj.d_sq,map_zero,
      sub_zero,sub_self]

end Step

/-- A choice of one filling chain for each X-simplex, with universal
vertex labels. It can be evaluated on every other Y-simplex. -/
abbrev Templates (X : Obj) (n : ℕ) :=
  X.simplex n → (X.prod (Obj.tuples (V n))).Ch (n+1)

def extend (T : Templates X n) : Operator X n :=
  fun _ => linearCombination ℤ fun p => (along X (read p.2)).push _ (T p.1)

lemma extend_gen (T : Templates X n) (p : (X.prod Y).simplex n) :
    extend T Y ((X.prod Y).gen p) = (along X (read p.2)).push _ (T p.1) := by
  rw [extend,Obj.gen,linearCombination_single,one_smul]

lemma extend_natural (T : Templates X n) : Natural (extend T) := by
  intro Y Z f z
  apply Obj.on_support ((extend T Z).comp ((along X f).push n))
    (((along X f).push (n+1)).comp (extend T Y)) z
  intro p _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_gen,extend_gen,extend_gen]
  exact read_commute f p.2 (T p.1)

end FiniteOrderTools.Strip.Product
