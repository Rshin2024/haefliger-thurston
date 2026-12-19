import AdjustWindow

/-! Correct a finite window with a time-consistent collection of
local primitives chosen on its stable coefficients. -/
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

def correction (Q : DiagramFilling (Sheets.W ι) p) (w : Q.Index → Bundle ι)
    (i : Q.Index) :=
  single i (coeff Q i) - (Sheets.W ι).run Q.X (single i (sign _ (Q.h i) (w i)))

def corrected (Q : DiagramFilling (Sheets.W ι) p) (w : Q.Index → Bundle ι) (m : ℕ) :=
  ∑ i∈live Q m, correction Q w i

variable (w : Q.Index → Bundle ι)

lemma corrected_eq (m : ℕ) :
    corrected Q w m = gather Q (coeff Q) m -
      (Sheets.W ι).run Q.X (gather Q (fun i => sign _ (Q.h i) (w i)) m) := by
  rw [corrected,gather,gather,map_sum,←Finset.sum_sub_distrib]
  rfl

lemma corrected_window : Window Q.stage (corrected Q w) := by
  intro n m e
  apply Cut.far_sub.mp
  rw [corrected_eq,corrected_eq,sub_sub_sub_comm,←map_sub]
  exact AddSubgroup.sub_mem _ (Cut.far_mono (Nat.le_succ _) (stable _ e))
    (Cut.far_step _ _ Q.np (stable _ e))

lemma corrected_boundary (m : ℕ) (i : Q.Index) (e : Q.stage i < m) :
    (Sheets.W ι).run Q.X (corrected Q w m) i = Q.source i := by
  have h := Cut.far_step _ (Sheets.W ι) Q.np (original Q m)
  rw [map_sub] at h
  rw [corrected_eq,map_sub,Left.run_sq,sub_zero,Cut.far_sub.mp h _ e]
  exact Q.fill.edge _ i (Nat.lt_succ_of_lt e)

lemma corrected_low (a : w i = 0) :
    correction Q w i = single i (coeff Q i) := by
  rw [correction,a,map_zero,single_zero,map_zero,sub_zero]

lemma corrected_high (a : (Sheets.W ι).d (w i) = coeff Q i) :
    correction Q w i = -(Sheets.W ι).attach (Q.X.row i) (sign _ (Q.h i) (w i)) := by
  rw [correction,Left.run_single,sign_natural,sign_twice,a,←sub_sub,sub_self,zero_sub]

end HaefligerThurston.Sheets.Adjust
