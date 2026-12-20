import FiniteDirect.CylinderPrismData
import FiniteDirect.StripHomology

/-!
# A relative chain on the two ends of the cylinder

Only the facets of the identity tuple and their restrictions are used.
They all omit a spatial vertex. The auxiliary value assigned to other
tuples therefore never enters the signed prism or its two end chains.
-/

noncomputable section
namespace FiniteDirect.Recovery.Cylinder
open FiniteOrderTools Strip FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity] {n k j m : ℕ} {u : Family n k}

namespace Signed

open Classical in
def label (A : Assign u) (S : Sweep k) (v : V j → Fin (k+2) × Bool) : Cell n j :=
  if hv : Miss v then A.app (S.run v hv) (S.smooth v hv) else Box.zero _ _

theorem label_eq (A : Assign u) (S : Sweep k) (v : V j → Fin (k+2) × Bool)
    (hv : Miss v) : label A S v = A.app (S.run v hv) (S.smooth v hv) := by
  rw [label,dite_eq_left hv]

theorem label_pull (A : Assign u) (S : Sweep k) (v : V j → Fin (k+2) × Bool)
    (hv : Miss v) (w : V m → V j) :
    Box.pull w (label A S v) = label A S (v ∘ w) := by
  have hw : Miss (v ∘ w) := by
    obtain ⟨i,h⟩ := hv
    exact ⟨i,fun a => h (w a)⟩
  rw [label_eq A S v hv,label_eq A S _ hw]
  exact A.natural _ _ w _ _ (S.natural v hv w hw)

abbrev domain (k : ℕ) := Obj.tuples (Fin (k+2))

def root (k : ℕ) : (domain k).simplex (k+1) := id

def movie (A : Assign u) (S : Sweep k) :
    Movie (domain k) (obj (center n)) where
  ok x := ∃ i, ∀ a, x a ≠ i
  run x v := label A S (fun a => (x (v a).1,(v a).2))
  face {l q x} hx i v := by
    obtain ⟨t,ht⟩ := hx
    exact label_pull A S (fun a => (x (v a).1,(v a).2)) ⟨t,fun a => ht (v a).1⟩ i.succAbove
  side _ _ _ := rfl

/-- Each face of the top tuple gives the specified cell at either end. -/
theorem at_end (A : Assign u) (S : Sweep k) (c : Bool) (i : Fin (k+2)) :
    (movie A S).endpoint c ((domain k).face i (root k)) = u c i := by
  let v := fun a => (i.succAbove a,c)
  have hv : Miss v := ⟨i,fun a => Fin.succAbove_ne i a⟩
  change label A S v = _
  rw [label_eq A S v hv]
  have he : S.run v hv = sideFace c i := S.endpoint c i hv
  exact (show ∀ f : C(Δ k,X k), ∀ h : Smooth f, f = sideFace c i →
    A.app f h = u c i from fun f h e => by subst f; exact A.endpoint c i h) _ _ he

def boundary (k : ℕ) : (domain k).Ch k :=
  (domain k).d k ((domain k).gen (root k))

theorem boundary_end (A : Assign u) (S : Sweep k) (c : Bool) :
    (movie A S).send c k (boundary k) = shell (u c) := by
  rw [boundary,Obj.d_gen,map_sum,shell]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,Movie.send_gen,at_end]

theorem boundary_ok (A : Assign u) (S : Sweep k) :
    ∀ x ∈ (boundary k).support, (movie A S).ok x := by
  intro x hx
  by_contra h
  apply Finsupp.mem_support_iff.mp hx
  rw [boundary,Obj.d_gen,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hne : x ≠ (domain k).face i (root k) := by
    intro e
    exact h ⟨i,fun a => by rw [e]; exact Fin.succAbove_ne i a⟩
  rw [Finsupp.smul_apply,Obj.gen,Finsupp.single_eq_of_ne hne,smul_zero]

end Signed

theorem prism {u : Family n k} (A : Assign u) (S : Sweep k) :
    ∃ w : (obj (center n)).Ch (k+1),
      (obj (center n)).d k w = shell (u true) - shell (u false) := by
  cases k with
  | zero =>
    obtain ⟨b,hb⟩ := Box.reduced (center n)
    have he : u true = u false := funext fun i => (hb _).trans (hb _).symm
    exact ⟨0,by rw [map_zero,he,sub_self]⟩
  | succ k =>
    have hz : (Signed.domain (k+1)).d k (Signed.boundary (k+1)) = 0 :=
      (Signed.domain (k+1)).d_sq _
    obtain ⟨w,hw⟩ := (Signed.movie A S).cycle _ (Signed.boundary_ok A S) hz
    rw [Signed.boundary_end,Signed.boundary_end] at hw
    exact ⟨w,hw⟩

end FiniteDirect.Recovery.Cylinder

#print axioms FiniteDirect.Recovery.Cylinder.prism
