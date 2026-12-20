import FiniteDirect.RelationsPlot
import FiniteDirect.StripHomology

/-!
# The relative integral prism at a marked sphere

Use only the proper faces of the identity tuple and their restrictions.
Their spatial vertices omit at least one label, so the auxiliary default
on other tuples plays no role. The terminal chain is the marked shell.
The initial chain is read from the specified maps into the first block.
-/
noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Strip FiniteTransport FiniteTransport.Box
open Cylinder (Miss)

variable {J ι : Type} [Fintype J] [Fintype ι] [FiniteDirect.Regularity]
    {n k j m : ℕ} {B : Board J ι k} {u : Family ι n k} {c : ι}
    {f : Fin (k+2) → Parameters k → J → ℝ}

namespace Signed

open Classical in
def label (A : Assign B u) (S : Sweep B c f) (v : V j → Fin (k+2) × Bool) : Cell n j :=
  if hv : Miss v then A.app (S.run v hv) (S.smooth v hv) else Box.zero _ _

theorem label_eq (A : Assign B u) (S : Sweep B c f) (v : V j → Fin (k+2) × Bool)
    (hv : Miss v) : label A S v = A.app (S.run v hv) (S.smooth v hv) := by
  rw [label,dite_eq_left hv]

theorem label_pull (A : Assign B u) (S : Sweep B c f) (v : V j → Fin (k+2) × Bool)
    (hv : Miss v) (w : V m → V j) :
    Box.pull w (label A S v) = label A S (v ∘ w) := by
  have hw : Miss (v ∘ w) := by
    obtain ⟨i,h⟩ := hv
    exact ⟨i,fun a => h (w a)⟩
  rw [label_eq A S v hv,label_eq A S _ hw]
  exact A.natural _ _ w _ _ (S.natural v hv w hw)

abbrev domain (k : ℕ) := Obj.tuples (Fin (k+2))

def root (k : ℕ) : (domain k).simplex (k+1) := id

def movie (A : Assign B u) (S : Sweep B c f) :
    Movie (domain k) (obj (center n)) where
  ok x := ∃ i, ∀ a, x a ≠ i
  run x v := label A S (fun a => (x (v a).1,(v a).2))
  face {l q x} hx i v := by
    obtain ⟨t,ht⟩ := hx
    exact label_pull A S (fun a => (x (v a).1,(v a).2)) ⟨t,fun a => ht (v a).1⟩ i.succAbove
  side _ _ _ := rfl

theorem terminal (A : Assign B u) (S : Sweep B c f) (i : Fin (k+2)) :
    (movie A S).endpoint true ((domain k).face i (root k)) = u c i := by
  let v := fun a => (i.succAbove a,true)
  have hv : Miss v := ⟨i,fun a => Fin.succAbove_ne i a⟩
  change label A S v = _
  rw [label_eq A S v hv]
  have he : S.run v hv = sideFace B c i := S.terminal i hv
  exact (show ∀ p : C(Δ k,X B), ∀ hp : Smooth p, p = sideFace B c i →
    A.app p hp = u c i from fun p hp e => by subst p; exact A.endpoint c i hp) _ _ he

theorem initial (A : Assign B u) (S : Sweep B c f) (v : Fin (k+2) → Cell n k)
    (h : ∀ i (p : C(Δ k,X B)) (hp : Smooth p),
      (∀ x, coord (p x) = start k (f i x.val)) → A.app p hp = v i) (i : Fin (k+2)) :
    (movie A S).endpoint false ((domain k).face i (root k)) = v i := by
  let w := fun a => (i.succAbove a,false)
  have hw : Miss w := ⟨i,fun a => Fin.succAbove_ne i a⟩
  change label A S w = _
  rw [label_eq A S w hw]
  exact h i _ _ (S.initial i hw)

def boundary (k : ℕ) : (domain k).Ch k :=
  (domain k).d k ((domain k).gen (root k))

theorem boundary_end (A : Assign B u) (S : Sweep B c f) (t : Bool)
    (v : Fin (k+2) → Cell n k)
    (hv : ∀ i, (movie A S).endpoint t ((domain k).face i (root k)) = v i) :
    (movie A S).send t k (boundary k) = shell v := by
  rw [boundary,Obj.d_gen,map_sum,shell]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,Movie.send_gen,hv]

theorem boundary_ok (A : Assign B u) (S : Sweep B c f) :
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

theorem prism (A : Assign B u) (S : Sweep B c f)
    (v : Fin (k+2) → Cell n k)
    (h : ∀ i (p : C(Δ k,X B)) (hp : Smooth p),
      (∀ x, coord (p x) = start k (f i x.val)) → A.app p hp = v i) :
    ∃ w : (obj (center n)).Ch (k+1),
      (obj (center n)).d k w = shell (u c) - shell v := by
  cases k with
  | zero =>
    obtain ⟨b,hb⟩ := Box.reduced (center n)
    have he : u c = v := funext fun i => (hb _).trans (hb _).symm
    exact ⟨0,by rw [map_zero,he,sub_self]⟩
  | succ k =>
    have hz : (Signed.domain (k+1)).d k (Signed.boundary (k+1)) = 0 :=
      (Signed.domain (k+1)).d_sq _
    obtain ⟨w,hw⟩ := (Signed.movie A S).cycle _ (Signed.boundary_ok A S) hz
    rw [Signed.boundary_end A S true (u c) (Signed.terminal A S),
      Signed.boundary_end A S false v (Signed.initial A S v h)] at hw
    exact ⟨w,hw⟩

end FiniteDirect.Recovery.Relations
