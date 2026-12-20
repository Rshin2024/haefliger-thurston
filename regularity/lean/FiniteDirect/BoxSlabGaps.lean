import FiniteDirect.Order
import FiniteDirect.BoxSlabCut
import FiniteDirect.StripGaps

/-! Simultaneous blank slices give precisely the prescribed markings. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

namespace Slab
variable (D : Slab n) {a b t : ℝ} {L H : Prop} {C : Finset ℝ} {x : E n}


def plain (D : Slab n) (a b : ℝ) := D.region a b False False ∅
def marked (D : Slab n) (a b : ℝ) (C : Finset ℝ) := D.region a b False False C

def common (D : Slab n) (a b : ℝ) (C : Finset ℝ) :=
  Part.all (gap (D.plain a b) D.r) C

omit [FiniteDirect.Regularity] in
lemma forget (D : Slab n) (a b : ℝ) (C : Finset ℝ) :
    Sub (D.plain a b) (D.marked a b C) := by
  refine ⟨fun _ h => h,?_⟩
  rintro x ⟨hx,h|h|h|h⟩
  · exact ⟨hx,.inl h⟩
  · exact h.1.elim
  · exact h.1.elim
  · exact False.elim (Finset.notMem_empty _ h)

lemma combined {u : Germ (D.plain a b) k} (h : (D.common a b C).mem u) :
    Valid (D.marked a b C) (rep u) := by
  refine ⟨(valid u).chart,?_⟩
  rintro z x ⟨hx,hs|hl|hh|hc⟩
  · exact (valid u).fixed _ _ ⟨hx,.inl hs⟩
  · exact hl.1.elim
  · exact hh.1.elim
  · exact h (x D.r) hc z x hx rfl

def collect (D : Slab n) (a b : ℝ) (C : Finset ℝ) :
    Strip.Map (D.common a b C).obj (obj (D.marked a b C)) where
  app x := ofData _ _ (D.combined x.property)
  natural v u := by
    change ofData _ (rep (pull v u.val)) _ = pull v (ofData _ _ (D.combined u.property))
    rw [pull_ofData]
    exact ofData_eq.mpr (fun a x hx => rep_pull v u.val a x hx)

lemma collect_bijective (a b : ℝ) (C : Finset ℝ) (k : ℕ) :
    Function.Bijective ((D.collect a b C).app (k:=k)) := by
  constructor
  · intro x y e
    exact Subtype.ext ((eq_iff x.val y.val).mpr
      (fun s z hz => (ofData_eq.mp e) s z hz))
  · intro u
    let q : Germ (D.marked a b C) k := u
    let w := (D.forget a b C).proj q
    have hw : (D.common a b C).mem w := by
      intro t ht z x hx he
      have g := (D.forget a b C).rep_eq q z x hx
      have e := (valid q).fixed z x ⟨hx,.inr (.inr (.inr (he.symm ▸ ht)))⟩
      exact (g.and e).mono fun _ l => l.1.trans l.2
    refine ⟨⟨w,hw⟩,?_⟩
    exact Eq.trans (ofData_eq.mpr (show EqOn (D.marked a b C) (rep w) (rep q) from
      fun s z hz => (D.forget a b C).rep_eq q s z hz)) (ofData_rep q)

lemma common_fills {N : ℕ} (h : Acyclic (obj (D.marked a b C)) N) :
    Acyclic (D.common a b C).obj N :=
  pull_vanishing (D.collect a b C) (D.collect_bijective a b C) h

end Slab

end FiniteTransport.Box
