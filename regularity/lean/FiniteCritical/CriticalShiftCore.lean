import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Disjoint slots and conjugation by the shift

This is the permutation argument of section 8. The chart data are arbitrary.
A later file specializes these hypotheses to the geometric slots. Importantly,
the carrier permutation of an infinite family is characterized on *all* points,
including points of accumulation outside every slot.
-/

namespace Critical.Shift

open Equiv Set
open scoped commutatorElement

variable {X : Type*} {S : Set X} {F : ℕ → Perm X}
  {T U V : Perm X} {p q : ℕ → Perm X}

/-- An element acts trivially off a prescribed region. -/
def Supported (S : Set X) (g : Perm X) : Prop := ∀ x ∉ S, g x = x

lemma Supported.one (S : Set X) : Supported S 1 := fun x _ => Perm.one_apply x

lemma Supported.mul {a b : Perm X} (ha : Supported S a) (hb : Supported S b) :
    Supported S (a * b) := by
  intro x hx
  rw [Perm.mul_apply,hb x hx,ha x hx]

lemma Supported.inv {a : Perm X} (ha : Supported S a) : Supported S a⁻¹ := by
  intro x hx
  apply a.injective
  exact (a.apply_symm_apply x).trans (ha x hx).symm

lemma Supported.maps {a : Perm X} (ha : Supported S a) {x : X} (hx : x ∈ S) :
    a x ∈ S := by
  by_contra h
  have e : a x = x := a.injective (ha (a x) h)
  exact h (e.symm ▸ hx)

lemma Supported.comm {a b : Perm X} (ha : Supported S a) (hb : Supported S b) :
    Supported S ⁅a,b⁆ := by
  rw [commutatorElement_def]
  exact ((ha.mul hb).mul ha.inv).mul hb.inv

/-- A sequence of slot charts carries the supports of the consecutive copies. -/
structure Track (S : Set X) (F : ℕ → Perm X) (T : Perm X) : Prop where
  root : ∀ x ∈ S, F 0 x = x
  disj : ∀ j, Disjoint S (F (j+1) '' S)
  step : ∀ j x, x ∈ S → T (F j x) = F (j+1) x

/-- Specification of a simultaneous permutation on the chart images. -/
structure Reads (S : Set X) (F : ℕ → Perm X) (p : ℕ → Perm X) (U : Perm X) : Prop where
  local_eq : ∀ j x, x ∈ S → U (F j x) = F j (p j x)
  away : Supported (⋃ j, F j '' S) U

/-- Insert the identity in the first slot. -/
def next (p : ℕ → Perm X) : ℕ → Perm X
| 0 => 1
| j+1 => p j

lemma next_supported (h : ∀ j, Supported S (p j)) :
    ∀ j, Supported S (next p j)
| 0 => Supported.one S
| j+1 => h j

namespace Reads

lemma one (S : Set X) (F : ℕ → Perm X) : Reads S F (fun _ => 1) 1 :=
  ⟨fun _ _ _ => rfl, Supported.one _⟩

lemma unique (h : Reads S F p U) (k : Reads S F p V) : U = V := by
  apply Perm.ext
  intro x
  by_cases e : x ∈ ⋃ j, F j '' S
  · obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp e
    rw [h.local_eq j y hy,k.local_eq j y hy]
  · exact (h.away x e).trans (k.away x e).symm

lemma mul (h : Reads S F p U) (k : Reads S F q V) (s : ∀ j, Supported S (q j)) :
    Reads S F (fun j => p j * q j) (U * V) := by
  refine ⟨?_, h.away.mul k.away⟩
  intro j x hx
  rw [Perm.mul_apply,k.local_eq j x hx,h.local_eq j _ ((s j).maps hx),Perm.mul_apply]

lemma inv (h : Reads S F p U) (s : ∀ j, Supported S (p j)) :
    Reads S F (fun j => (p j)⁻¹) U⁻¹ := by
  refine ⟨?_,h.away.inv⟩
  intro j x hx
  apply U.injective
  rw [h.local_eq j _ ((s j).inv.maps hx)]
  exact (U.apply_symm_apply _).trans (congrArg (F j) ((p j).apply_symm_apply x).symm)

lemma comm (h : Reads S F p U) (k : Reads S F q V) (s : ∀ j, Supported S (p j))
    (t : ∀ j, Supported S (q j)) : Reads S F (fun j => ⁅p j, q j⁆) ⁅U,V⁆ := by
  simp only [commutatorElement_def]
  exact ((h.mul k t).mul (h.inv s) (fun j => (s j).inv)).mul
    (k.inv t) (fun j => (t j).inv)


/-- Conjugation by the physical shift does not leave residue at any
point outside the slots, including the limiting set. -/
lemma shift (d : Track S F T) (h : Reads S F p U) (s : ∀ j, Supported S (p j)) :
    Reads S F (next p) (T * U * T⁻¹) := by
  have past (y : X) (hy : ∀ j, y ∉ F (j+1) '' S) :
      (T * U * T⁻¹) y = y := by
    have no : T⁻¹ y ∉ ⋃ j, F j '' S := by
      intro hm
      obtain ⟨j,x,hx,hxy⟩ := mem_iUnion.mp hm
      apply hy j
      exact ⟨x,hx, (d.step j x hx).symm.trans
        ((congrArg T hxy).trans (T.apply_symm_apply y))⟩
    rw [Perm.mul_apply,Perm.mul_apply,h.away _ no]
    exact T.apply_symm_apply _
  constructor
  · intro j x hx
    cases j with
    | zero =>
      have mem : F 0 x ∈ S := by rwa [d.root x hx]
      exact past _ (fun j => disjoint_left.mp (d.disj j) mem)
    | succ j =>
      have a : T⁻¹ (F (j+1) x) = F j x := by
        rw [←d.step j x hx]
        exact T.symm_apply_apply _
      rw [Perm.mul_apply, Perm.mul_apply,a,h.local_eq j x hx]
      exact d.step j _ ((s j).maps hx)
  · intro y hy
    exact past y (fun j z => hy (mem_iUnion.mpr ⟨j+1,z⟩))

/-- A simultaneous map with every positive copy trivial is literally its
root representative on the ambient space. -/
lemma root_eq (d : Track S F T) (h : Reads S F p U)
    (s : Supported S (p 0)) (v : ∀ j, p (j+1) = 1) : U = p 0 := by
  have aux : Reads S F p (p 0) := by
    constructor
    · intro j x hx
      cases j with
      | zero => rw [d.root x hx,d.root (p 0 x) (s.maps hx)]
      | succ k =>
        have outside : F (k+1) x ∉ S :=
          fun he => disjoint_left.mp (d.disj k) he ⟨x,hx,rfl⟩
        rw [s _ outside,v,Perm.one_apply]
    · intro y hy
      exact s _ (fun he => hy (mem_iUnion.mpr ⟨0,y,he,d.root _ he⟩))
  exact h.unique aux

end Reads

end Critical.Shift

