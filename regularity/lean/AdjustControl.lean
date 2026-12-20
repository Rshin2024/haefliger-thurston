import AdjustRepair

/-! Location and kernel control for every output coefficient. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} 
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}
open Wall Paths Finsupp
variable {Q : DiagramFilling (Sheets.W ι) p}
    {C : Localize.Control D Q} {J₀ : Q.Index → List ι}
    {f : ℕ → ℕ} {b a : ℕ} {i : Q.Index}

variable {w : Q.Index → Bundle ι}
namespace Repair
variable (u : Before C J₀ k b f) (g : Repair C J₀ k a f D' w)
include u g

lemma membership (e : i ∈ live Q m) : correction Q w i ∈ kernels (Q:=Q) J₀ := by
  by_cases h : Q.h i=p
  · obtain ⟨_,c,t⟩ := g.rise i (live_iff.mp e).1 h
    rw [corrected_high _ t]
    exact AddSubgroup.neg_mem _ (contribution u i (sign_mem _ (show w i ∈ kernelAt _ from c)))
  rw [corrected_low _ (g.low i h)]
  exact entries_one (show coeff Q i ∈ kernelAt (J₀ i) from u.marked _ _)

lemma kernels_all (m : ℕ) (i : Q.Index) : memberOf (J₀ i) (corrected Q w m i) := by
  have t : corrected Q w m ∈ kernels (Q:=Q) J₀ := sum_mem fun _ h => g.membership u h
  exact t i

omit u in
lemma time (e : i ∈ live Q m) :
    correction Q w i ∈ Cut.over (Bundle ι) (fun z => Q.stage z ≤ m+1) := by
  have a := (live_iff.mp e).2
  by_cases h : Q.h i=p
  · rw [corrected_high _ (g.rise i (live_iff.mp e).1 h).2.2]
    apply AddSubgroup.neg_mem
    intro j b
    have t : j ∉ (Q.X.row i).support :=
      fun t => b ((Q.np _ _ t).2.trans (Nat.add_le_add_right a _))
    rw [Left.attach_apply,notMem_support_iff.mp t,map_zero,AddMonoidHom.zero_apply]
  rw [corrected_low _ (g.low i h)]
  apply Cut.over_one
  exact Nat.le_succ_of_le a

omit u in
lemma positions (m : ℕ) :
    ∀ i∈(corrected Q w m).support, Q.stage i ≤ m+1 :=
  Cut.over_iff.mp (show corrected Q w m ∈ Cut.over _ (fun z => Q.stage z≤m+1)
    from sum_mem fun _ e => g.time e)

end Repair
end HaefligerThurston.Sheets.Adjust
