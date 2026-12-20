import AdjustSheets

/-! Read the stable coefficient once at each index. A window uses
one extra level before taking the boundary of its local corrections. -/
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


def coeff (Q : DiagramFilling (Sheets.W ι) p) := Paths.limit Q.stage Q.pieces

def live (Q : DiagramFilling (Sheets.W ι) p) (m : ℕ) :=
  (Q.pieces (m+1)).support.filter (fun i => Q.stage i ≤ m)

lemma live_iff : i ∈ live Q m ↔ coeff Q i ≠ 0 ∧ Q.stage i ≤ m := by
  rw [live,Finset.mem_filter,mem_support_iff]
  constructor <;> intro e <;> refine ⟨?_,e.2⟩
  · rw [coeff,Q.fill.stable.limit_eq i (Nat.lt_succ_of_le e.2)]
    exact e.1
  · rw [←Q.fill.stable.limit_eq i (Nat.lt_succ_of_le e.2)]
    exact e.1

lemma count {M : Type} [AddCommGroup M] {P : I → ℕ → M → Prop} {h : I→ℕ}
    {v : I →₀ M} (u : Terms (Cut.entry h P p) k v) : v.support.card ≤ k := by
  induction u with
  | zero => simp
  | single e =>
    obtain ⟨i,d,z,_,_,rfl⟩ := e
    exact (Finset.card_le_card (support_single_subset (a:=i) (b:=z))).trans_eq
      (Finset.card_singleton i)
  | neg _ ih => rw [support_neg];exact ih
  | add _ _ ih ik =>
    exact (Finset.card_le_card support_add).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ih ik))
  | enlarge _ e ih => exact ih.trans e

lemma size (u : Before C J₀ k b f) (m : ℕ) : (live Q m).card ≤ f (m+1) :=
  (Finset.card_filter_le _ _).trans (count (u.terms (m+1)))

def gather (Q : DiagramFilling (Sheets.W ι) p) (w : Q.Index → Bundle ι) (m : ℕ) :=
  ∑ i∈live Q m, single i (w i)

lemma observe (w : Q.Index → Bundle ι) (m : ℕ) (i : Q.Index) :
    gather Q w m i = if i∈live Q m then w i else 0 := by
  rw [gather,finsetSum_apply]
  simp only [Finsupp.single_apply,Finset.sum_ite_eq']

lemma stable (w : Q.Index → Bundle ι) (e : n≤m) :
    gather Q w n - gather Q w m ∈ Cut.far (Bundle ι) Q.stage (n+1) := by
  apply Cut.far_sub.mpr
  intro i hi
  simp only [observe,live_iff,Nat.le_of_lt_succ hi,(Nat.le_of_lt_succ hi).trans e,and_true]

lemma original (Q : DiagramFilling (Sheets.W ι) p) (m : ℕ) :
    gather Q (coeff Q) m - Q.pieces (m+1) ∈ Cut.far (Bundle ι) Q.stage (m+1) := by
  apply Cut.far_sub.mpr
  intro i hi
  simp only [observe,live_iff,←show coeff Q i=Q.pieces (m+1) i from
    Q.fill.stable.limit_eq _ hi]
  by_cases a : coeff Q i=0 <;> simp [a,Nat.le_of_lt_succ hi]

end HaefligerThurston.Sheets.Adjust
