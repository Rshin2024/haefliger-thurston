import FiniteDirect.Order
import FiniteDirect.PlaqueExtend
import FiniteDirect.PlaquePull

/-! The simplicial set of local transport germs. Pullbacks act on
the raw local data, before any choice of global transport. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff
variable {k n : ℕ} {T U : Data n k} {r : ℝ}

open CategoryTheory Simplicial

abbrev Representative (n k : ℕ) := {T : Data n k // Local T}

def relation (n k : ℕ) : Setoid (Representative n k) where
  r T U := Agree T.val U.val
  iseqv := ⟨fun _ => .refl _,fun h => h.symm,fun h w => h.trans w⟩

abbrev Germs (n k : ℕ) := Quotient (relation n k)

def germOf (T : Data n k) (h : Local T) : Germs n k := Quotient.mk _ ⟨T,h⟩

lemma germOf_eq {h : Local T} {e : Local U} :
    germOf T h = germOf U e ↔ Agree T U := Quotient.eq

def pull {m : ℕ} (n : ℕ) (v : Fin (m+1) → Fin (k+1)) : Germs n k → Germs n m :=
  Quotient.lift (fun T : Representative n k =>
    germOf (restrict v T.val) (local_pull v T.property))
    (fun _ _ h => germOf_eq.mpr (agree_pull v h))

lemma pull_germOf {m : ℕ} (v : Fin (m+1) → Fin (k+1)) (T : Data n k) (h : Local T) :
    pull n v (germOf T h) = germOf (restrict v T) (local_pull v h) := rfl

lemma pull_self (a : Germs n k) : pull n id a = a := by
  obtain ⟨⟨T,h⟩,rfl⟩ := Quotient.exists_rep a
  apply germOf_eq.mpr
  rw [pull_id]
  exact .refl _

lemma pull_twice {j m : ℕ} (v : Fin (m+1) → Fin (k+1)) (w : Fin (j+1) → Fin (m+1))
    (a : Germs n k) : pull n w (pull n v a) = pull n (v ∘ w) a := by
  obtain ⟨⟨T,h⟩,rfl⟩ := Quotient.exists_rep a
  apply germOf_eq.mpr
  rw [pull_comp]
  exact .refl _

def space (n : ℕ) : SSet.{0} where
  obj s := Germs n s.unop.len
  map f := ↾(pull n f.unop.toOrderHom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun a => pull_self a
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a =>
    (pull_twice f.unop.toOrderHom g.unop.toOrderHom a).symm

def forget (n k : ℕ) (T : Simplex n k) : Germs n k :=
  germOf T.val (valid_local T.property)

lemma forget_bijective (n k : ℕ) : Function.Bijective (forget n k) := by
  constructor
  · intro T U he
    exact Subtype.ext (unique T.property U.property (germOf_eq.mp he))
  intro a
  obtain ⟨⟨T,h⟩,rfl⟩ := Quotient.exists_rep a
  obtain ⟨V,⟨hv,e⟩,_⟩ := unique_extension h
  exact ⟨⟨V,hv⟩,germOf_eq.mpr e.symm⟩

def correspondence (n : ℕ) : FiniteTransport.simplicial n ≅ space n :=
  NatIso.ofComponents
    (fun s => (Equiv.ofBijective _ (forget_bijective n s.unop.len)).toIso)
    (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end FiniteTransport.Plaque
