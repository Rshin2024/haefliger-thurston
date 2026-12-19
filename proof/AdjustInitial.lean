import AdjustZero

/-! A precondition on the uncorrected filling. Every assertion is
already available after the sheet resolution. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} {g : Point n → AffinePlot.Sheets.Lifts ι}
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}
open Wall Paths Finsupp
variable {Q : DiagramFilling (Sheets.W ι) p}
    {C : Localize.Control D Q} {J₀ : Q.Index → List ι}
    {f : ℕ → ℕ} {b a : ℕ} {i : Q.Index}


def entry (C : Localize.Control D Q) (k : ℕ) (i : Q.Index) (n : ℕ) (y : Bundle ι) :=
  (C.label i).active ∧ Eligible D k (Q.stage i) (C.label i).walls n y

structure Before (C : Localize.Control D Q) (J₀ : Q.Index → List ι) (k b : ℕ) (f : ℕ → ℕ) :
    Prop where
  root : J₀ Q.root = []
  restrict : ∀ i j, j ∈ (Q.X.row i).support → J₀ j ⊆ J₀ i
  terms : ∀ m, Terms (Cut.entry Q.h (entry C k) (p+1)) (f m) (Q.pieces m)
  marked : ∀ m i, Sheets.memberOf (J₀ i) (Q.pieces m i)
  original : Terms (Eligible D k 0 (C.label Q.root).walls p) b Q.value
  initial : Sheets.memberOf [] Q.value

namespace Before
variable (u : Before C J₀ k b f)
include u

lemma low (e : i ∈ (Q.pieces m).support) :
    (C.label i).active ∧ Q.h i ≤ p+1 :=
  ⟨Cut.over_iff.mp (Cut.supported_entry (R:=fun i => (C.label i).active)
    (fun _ _ _ h => h.1) (u.terms m)) _ e,((Sheets.W ι).entry (Q.fill.degree m) i e).1⟩

lemma extract (m : ℕ) (i : Q.Index) :
    Terms (Eligible D k (Q.stage i) (C.label i).walls (p+1-Q.h i))
      (f m) (Q.pieces m i) := by
  rw [←mul_one (f m)]
  apply (u.terms m).map (Finsupp.applyAddHom i)
  rintro _ ⟨j,d,z,t,⟨_,g⟩,rfl⟩
  change Terms _ 1 (single j z i)
  by_cases e : i=j
  · subst j
    rw [single_eq_same,show p+1-Q.h i=d by omega]
    exact Terms.single g
  rw [single_eq_of_ne e]
  exact Terms.empty

variable [Nonempty ι]
lemma height (e : i ∈ (Q.pieces m).support) : Q.h i≤p := by
  by_contra! h
  have a := u.extract m i
  rw [Nat.sub_eq_zero_of_le h] at a
  exact mem_support_iff.mp e (bottom a (u.marked _ _))

end Before
end HaefligerThurston.Sheets.Adjust
