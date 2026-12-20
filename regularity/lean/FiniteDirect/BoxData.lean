import FiniteDirect.Order
import FiniteDirect.AtlasDefinition

/-!
# Transverse simplices on a spatial region

The spatial set K is where the family is read. On B its germ must
be horizontal. The two-endpoint transport is specified up to germ at
the diagonal over K. Neighborhoods use the full spatial vector space.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff


structure Region (n : ℕ) where
  K : Set (E n)
  B : Set (E n)

def unitRegion (n : ℕ) : Region n :=
  ⟨{x | ∀ i : Fin n, -1 ≤ x i ∧ x i ≤ 1},∅⟩

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

def plane (r : Fin n) (t : ℝ) : Set (E n) := {x | x r = t}

structure Valid (R : Region n) (T : Data n k) : Prop where
  chart : ∀ a x, x ∈ R.K → ChartAt T a x
  fixed : ∀ a x, x ∈ R.B → Here T (constant n k) a x

def EqOn (R : Region n) (T U : Data n k) : Prop :=
  ∀ a x, x ∈ R.K → Here T U a x

omit [FiniteDirect.Regularity] in
lemma EqOn.refl (R : Region n) (T : Data n k) : EqOn R T T :=
  fun _ _ _ => Eventually.of_forall fun _ => rfl

omit [FiniteDirect.Regularity] in
lemma EqOn.symm (h : EqOn R T U) : EqOn R U T :=
  fun a x hx => (h a x hx).mono fun _ e => e.symm

omit [FiniteDirect.Regularity] in
lemma EqOn.trans (h : EqOn R T U) (g : EqOn R U W) : EqOn R T W :=
  fun a x hx => ((h a x hx).and (g a x hx)).mono fun _ e => e.1.trans e.2

abbrev Raw (R : Region n) (k : ℕ) := {T : Data n k // Valid R T}

def rel (R : Region n) (k : ℕ) : Setoid (Raw R k) where
  r t u := EqOn R t.val u.val
  iseqv := ⟨fun _ => EqOn.refl _ _,fun h => EqOn.symm h,fun h g => EqOn.trans h g⟩

abbrev Germ (R : Region n) (k : ℕ) := Quotient (rel R k)

def ofData (R : Region n) (T : Data n k) (h : Valid R T) : Germ R k :=
  Quotient.mk (rel R k) ⟨T,h⟩

lemma ofData_eq {h : Valid R T} {g : Valid R U} :
    ofData R T h = ofData R U g ↔ EqOn R T U := Quotient.eq

def rep (u : Germ R k) : Data n k := (Quotient.out u).val

lemma valid (u : Germ R k) : Valid R (rep u) := (Quotient.out u).property

lemma ofData_rep (u : Germ R k) : ofData R (rep u) (valid u) = u := Quotient.out_eq _

lemma rep_ofData (R : Region n) (T : Data n k) (h : Valid R T) :
    EqOn R (rep (ofData R T h)) T := ofData_eq.mp (ofData_rep _)

lemma eq_iff (u v : Germ R k) : u = v ↔ EqOn R (rep u) (rep v) := by
  rw [←ofData_eq (h:=valid u) (g:=valid v),ofData_rep,ofData_rep]

def Blank (u : Germ R k) (r : Fin n) (t : ℝ) : Prop :=
  ∀ a x, x ∈ R.K → x r = t → Here (rep u) (constant n k) a x

abbrev restrictData (v : Fin (m+1) → Fin (k+1)) (T : Data n k) : Data n m :=
  FiniteAtlasTools.endpoints v T

lemma Valid.pull (h : Valid R T) (v : Fin (m+1) → Fin (k+1)) : Valid R (restrictData v T) :=
  ⟨fun _ _ hx => FiniteAtlasTools.chart_pull v (h.chart _ _ hx),
    fun _ _ hx => FiniteAtlasTools.here_pull v (h.fixed _ _ hx)⟩

omit [FiniteDirect.Regularity] in
lemma EqOn.pull (h : EqOn R T U) (v : Fin (m+1) → Fin (k+1)) :
    EqOn R (restrictData v T) (restrictData v U) :=
  fun _ _ hx => FiniteAtlasTools.here_pull v (h _ _ hx)

def pull (v : Fin (m+1) → Fin (k+1)) (u : Germ R k) : Germ R m :=
  ofData R (restrictData v (rep u)) ((valid u).pull v)

lemma rep_pull (v : Fin (m+1) → Fin (k+1)) (u : Germ R k) :
    EqOn R (rep (pull v u)) (restrictData v (rep u)) := rep_ofData _ _ _

lemma pull_ofData (v : Fin (m+1) → Fin (k+1)) (h : Valid R T) :
    pull v (ofData R T h) = ofData R (restrictData v T) (h.pull v) :=
  ofData_eq.mpr ((rep_ofData _ _ _).pull v)

end FiniteTransport.Box
