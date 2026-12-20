import Disproof.GPotential

/-! # From compatible cycle evaluations to a cochain on the union -/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open scoped Classical

variable {X : Obj} {α V : Type} [AddCommGroup V] [vmod : Module ℤ V] {m : ℕ}

private lemma atom {P : Part X} {x : X.simplex m} (h : P.mem x) :
    P.Support (X.gen x) := by
  intro y hy
  have e : y = x := by simpa [Obj.gen] using hy
  exact e.symm ▸ h

theorem transgression (P : α → Part X) (S : Finset α) (r : X.Reduced)
    (low : ∀ T ⊆ S, T.Nonempty → Acyclic (Part.all P T).obj m)
    (F : α → α → X.Ch (m+1) →ₗ[ℤ] V)
    (triple : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ z : X.Ch (m+1),
      (P i).Support z → (P j).Support z → (P k).Support z → X.d m z = 0 →
      F i k z = F i j z + F j k z)
    (kill : ∀ i ∈ S, ∀ j ∈ S, ∀ z : X.Ch (m+2),
      (P i).Support z → (P j).Support z → F i j (X.d (m+1) z) = 0)
    {i j : α} (hi : i ∈ S) (hj : j ∈ S)
    (u v : X.Ch (m+2)) (hu : (P i).Support u) (hv : (P j).Support v)
    (same : X.d (m+1) u = X.d (m+1) v)
    (w : X.Ch (m+3)) (hw : (Part.any P S).Support w) (fill : X.d (m+2) w = u - v) :
    F i j (X.d (m+1) u) = 0 := by
  have hmod : vmod = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  subst vmod
  obtain ⟨A,hA⟩ := potentials P S r low F triple
  let value (x : X.simplex (m+2)) : V :=
    if h : ∃ a ∈ S, (P a).mem x then
      A h.choose (X.d (m+1) (X.gen x))
    else 0
  let L := Finsupp.linearCombination ℤ value
  have local_eq (b : α) (hb : b ∈ S) (z : X.Ch (m+2)) (hz : (P b).Support z) :
      L z = A b (X.d (m+1) z) := by
    apply Obj.on_support L ((A b).comp (X.d (m+1))) z
    intro x hx
    have h : ∃ a ∈ S, (P a).mem x := ⟨b,hb,hz x hx⟩
    have ha : (P h.choose).Support (X.gen x) := atom h.choose_spec.2
    have hb' : (P b).Support (X.gen x) := atom (hz x hx)
    have eq := hA h.choose h.choose_spec.1 b hb _ ha.d hb'.d (X.d_sq _)
    rw [kill _ h.choose_spec.1 _ hb _ ha hb'] at eq
    simp only [L,Obj.gen,Finsupp.linearCombination_single,one_smul,LinearMap.comp_apply,
      value,dite_eq_left h]
    exact sub_eq_zero.mp eq
  have bound : L (X.d (m+2) w) = 0 := by
    apply Obj.on_support (L.comp (X.d (m+2))) 0 w
    intro x hx
    obtain ⟨a,ha,he⟩ := hw x hx
    have hs : (P a).Support (X.gen x) := atom he
    rw [LinearMap.comp_apply,local_eq a ha _ hs.d,X.d_sq,map_zero]
    rfl
  have hv' : (P j).Support (X.d (m+1) u) := same.symm ▸ hv.d
  rw [← hA i hi j hj _ hu.d hv' (X.d_sq _)]
  rw [fill,map_sub,local_eq i hi _ hu,local_eq j hj _ hv,←same] at bound
  exact bound

end HTNegative.Reverse
