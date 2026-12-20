import FiniteDirect.Order
import FiniteDirect.BoxWindow
import FiniteDirect.PlaqueGlobal
import FiniteDirect.StripHomology

/-!
# Retraction from compactly supported transports onto the marked box

The chart is defined over the whole spatial Euclidean space. Its image
is exactly the box away from the fixed walls. For a box germ, compactness
gives a uniform support bound on pulling back. The global extension and
its uniqueness identify this pullback with an ordinary transport.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

open Change CategoryTheory.Limits

def transports (n : ℕ) : Strip.Obj where
  simplex := Simplex n
  pull := FiniteTransport.take
  pull_id := FiniteTransport.identity
  pull_comp v w u := (FiniteTransport.composite v w u).symm

/-- Degree-one acyclicity is the homological input to the geometric argument. -/
lemma transports_fill (n : ℕ)
    (h : IsZero ((FiniteTransport.simplicial n).homology (ModuleCat.of ℤ ℤ) 1)) :
    Acyclic (transports n) 1 := by
  apply ((transports n).acyclic_iff 1).mpr
  intro j hj hle
  have hj' : j = 1 := by omega
  subst j
  exact h

namespace Window
variable (win : Window R)

def expanded (win : Window R) (u : Germ R k) : Simplex n k :=
  let ht := global_transport (win.field (valid u))
  ⟨ht.exists.choose,ht.exists.choose_spec.1⟩

lemma through (u : Germ R k) (a : Δ k) (x : E n) :
    Here (expanded win u).val (wrap win.f (rep u)) a x :=
  (global_transport (win.field (valid u))).exists.choose_spec.2 a x

lemma restrict_through (v : V m → V k) (u : Germ R k) :
    expanded win (pull v u) = FiniteTransport.take v (expanded win u) := by
  apply Subtype.ext
  apply Plaque.unique (expanded win (pull v u)).property
    (FiniteTransport.take v (expanded win u)).property
  intro a x
  have t := carry win.f (win.entire x) (rep_pull v u a (win.f.map x) (win.live x))
  have e := (win.through u (stdSimplex.map v a) x).pull v
  exact ((win.through _ a x).trans t).trans e.symm

def out (win : Window R) : Strip.Map (obj R) (transports n) where
  app u := expanded win u
  natural := win.restrict_through

def inward (win : Window R) (u : Simplex n k) : Germ R k :=
  ofData _ _ (win.back_valid u.property.support (valid_local u.property).chartAt)

lemma inward_pull (v : V m → V k) (u : Simplex n k) :
    inward win (FiniteTransport.take v u) = pull v (inward win u) := by
  unfold inward
  rw [pull_ofData]
  rfl

def back (win : Window R) : Strip.Map (transports n) (obj R) where
  app t := win.inward t
  natural := win.inward_pull

lemma retract (u : Germ R k) : win.inward (win.expanded u) = u := by
  refine Eq.trans (ofData_eq.mpr ?_) (ofData_rep u)
  intro a x hx
  by_cases hb : x ∈ R.B
  · exact (win.back_fixed (win.expanded u).property.support hb a).trans
      ((valid u).fixed a x hb).symm
  · have h := (win.interior x).mpr ⟨hx,hb⟩
    exact (carry win.f.inverse h (win.through u a (win.f.map.symm x))).trans
      (Change.round win.f h ((valid u).chart a x hx))

theorem acyclic (win : Window R)
    (h : IsZero ((FiniteTransport.simplicial n).homology (ModuleCat.of ℤ ℤ) 1)) :
    Acyclic (obj R) 1 :=
  (transports_fill n h).retract win.out win.back (fun _ u => win.retract u)

#print axioms acyclic

end Window

end FiniteTransport.Box
