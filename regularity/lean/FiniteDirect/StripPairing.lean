import FiniteDirect.StripPrism

/-!
# Integral cycles tested by arbitrary abelian-valued cocycles

A cocycle can be paired with a cycle without choosing an isomorphism
from the categorical chain complex. Multiplicities and signs remain
explicit in the finite-sum formulas.
-/
noncomputable section
namespace FiniteOrderTools.Strip
open Finsupp

variable {X Y : Obj} {k N : ℕ} {A ι : Type} [AddCommGroup A]

def Cocycle (X : Obj) (w : X.simplex k → A) : Prop :=
  ∀ x : X.simplex (k+1), ∑ i : Fin (k+2), (-1:ℤ)^i.val • w (X.face i x) = 0

def pair (X : Obj) (w : X.simplex k → A) : X.Ch k →ₗ[ℤ] A :=
  linearCombination ℤ w

lemma pair_gen (w : X.simplex k → A) (x : X.simplex k) : pair X w (X.gen x) = w x := by
  rw [pair,Obj.gen,linearCombination_single,one_smul]

lemma Cocycle.boundary {w : X.simplex k → A} (h : Cocycle X w) (z : X.Ch (k+1)) :
    pair X w (X.d k z) = 0 := by
  rw [Obj.expand z,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro x _
  rw [map_zsmul,map_zsmul,Obj.d_gen,map_sum]
  simp only [map_zsmul,pair_gen,h x,smul_zero]

lemma Acyclic.cocycle (g : Acyclic X N) (hk : k+1 ≤ N) (w : X.simplex (k+1) → A)
    (h : Cocycle X w) {z : X.Ch (k+1)} (hz : X.d k z = 0) : pair X w z = 0 := by
  obtain ⟨v,rfl⟩ := g k hk z hz
  exact h.boundary _

theorem Acyclic.cocycle_sum (g : Acyclic X N) (hk : k+1 ≤ N) (w : X.simplex (k+1) → A)
    (h : Cocycle X w) (s : Finset ι) (c : ι → ℤ) (v : ι → X.simplex (k+1))
    (hz : X.d k (∑ i ∈ s, c i • X.gen (v i)) = 0) :
    ∑ i ∈ s, c i • w (v i) = 0 := by
  simpa only [map_sum,map_zsmul,pair_gen] using g.cocycle hk w h hz

theorem Movie.cocycle (H : Movie X Y) (w : Y.simplex (k+1) → A) (h : Cocycle Y w)
    (z : X.Ch (k+1)) (ok : ∀ x ∈ z.support, H.ok x) (hz : X.d k z = 0) :
    pair Y w (H.send true (k+1) z) = pair Y w (H.send false (k+1) z) := by
  obtain ⟨v,hv⟩ := H.cycle z ok hz
  rw [←sub_eq_zero,←map_sub,←hv]
  exact h.boundary _

theorem Movie.cocycle_sum (H : Movie X Y) (w : Y.simplex (k+1) → A) (h : Cocycle Y w)
    (s : Finset ι) (c : ι → ℤ) (v : ι → X.simplex (k+1))
    (ok : ∀ i ∈ s, H.ok (v i))
    (hz : X.d k (∑ i ∈ s, c i • X.gen (v i)) = 0) :
    ∑ i ∈ s, c i • w (H.endpoint true (v i)) =
      ∑ i ∈ s, c i • w (H.endpoint false (v i)) := by
  let T := supported ℤ ℤ {x : X.simplex (k+1) | H.ok x}
  have e : (∑ i ∈ s, c i • X.gen (v i)) ∈ T := T.sum_mem
    (fun i hi => T.smul_mem _ (single_mem_supported ℤ 1 (ok i hi)))
  simpa only [map_sum,map_zsmul,send_gen,pair_gen] using H.cocycle w h _ (fun _ hx => e hx) hz

end FiniteOrderTools.Strip
