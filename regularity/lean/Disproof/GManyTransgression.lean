import Disproof.GPotential

/-! # From compatible cycle evaluations to a cochain on the union -/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open scoped Classical

variable {X : Obj} {α V : Type} [AddCommGroup V] [vmod : Module ℤ V] {m : ℕ}

private lemma many_atom {P : Part X} {x : X.simplex m} (h : P.mem x) :
    P.Support (X.gen x) := by
  intro y hy
  have e : y = x := by simpa [Obj.gen] using hy
  exact e.symm ▸ h

theorem many_transgression (P : α → Part X) (S : Finset α) (r : X.Reduced)
    (low : ∀ T ⊆ S, T.Nonempty → Acyclic (Part.all P T).obj m)
    (F : α → α → X.Ch (m+1) →ₗ[ℤ] V)
    (triple : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ z : X.Ch (m+1),
      (P i).Support z → (P j).Support z → (P k).Support z → X.d m z = 0 →
      F i k z = F i j z + F j k z)
    (kill : ∀ i ∈ S, ∀ j ∈ S, ∀ z : X.Ch (m+2),
      (P i).Support z → (P j).Support z → F i j (X.d (m+1) z) = 0)
    {k : ℕ} (i j : Fin k → α) (hi : ∀ b, i b ∈ S) (hj : ∀ b, j b ∈ S)
    (u v : Fin k → X.Ch (m+2)) (hu : ∀ b, (P (i b)).Support (u b))
    (hv : ∀ b, (P (j b)).Support (v b)) (same : ∀ b, X.d (m+1) (u b) = X.d (m+1) (v b))
    (a : Fin k → ℤ) (w : X.Ch (m+3)) (hw : (Part.any P S).Support w)
    (fill : X.d (m+2) w = ∑ b, a b • (u b - v b)) :
    ∑ b, a b • F (i b) (j b) (X.d (m+1) (u b)) = 0 := by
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
    have ha : (P h.choose).Support (X.gen x) := many_atom h.choose_spec.2
    have hb' : (P b).Support (X.gen x) := many_atom (hz x hx)
    have eq := hA h.choose h.choose_spec.1 b hb _ ha.d hb'.d (X.d_sq _)
    rw [kill _ h.choose_spec.1 _ hb _ ha hb'] at eq
    simp only [L,Obj.gen,Finsupp.linearCombination_single,one_smul,LinearMap.comp_apply,
      value,dite_eq_left h]
    exact sub_eq_zero.mp eq
  have bound : L (X.d (m+2) w) = 0 := by
    apply Obj.on_support (L.comp (X.d (m+2))) 0 w
    intro x hx
    obtain ⟨a,ha,he⟩ := hw x hx
    have hs : (P a).Support (X.gen x) := many_atom he
    rw [LinearMap.comp_apply,local_eq a ha _ hs.d,X.d_sq,map_zero]
    rfl
  have eq (t : Fin k) :
      L (u t - v t) = F (i t) (j t) (X.d (m+1) (u t)) := by
    have hv' : (P (j t)).Support (X.d (m+1) (u t)) := (same t).symm ▸ (hv t).d
    rw [map_sub,local_eq _ (hi t) _ (hu t),local_eq _ (hj t) _ (hv t),←same t]
    exact hA _ (hi t) _ (hj t) _ (hu t).d hv' (X.d_sq _)
  rw [fill,map_sum] at bound
  simpa only [map_zsmul,eq] using bound

end HTNegative.Reverse
