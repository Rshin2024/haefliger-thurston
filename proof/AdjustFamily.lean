import AdjustInput

/-! Uniformity over a sequence of entire towers, including the
exceptional high orders in each early time window. -/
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

open Filter
open scoped Topology
variable {u : ℕ → Input ι p t k R} {P : Triangle.Plan ι p t k R}


theorem collective (P : Triangle.Plan ι p t k R) (a : k<t)
    (e : Tendsto (fun i => (u i).height) atTop (𝓝 0)) :
    ∃ B, Edge.NN B ∧ envelope ι R p k ≤ B ∧ ∀ᶠ i in atTop, (u i).admits P.M B := by
  have h (i : ℕ) : ∃ F, Edge.Through P.K F P.B (root (u i).height) ∧
      (root (u i).height ≤ P.c → (u i).admits P.M F) := by
    by_cases w : root (u i).height ≤ P.c
    · obtain ⟨F,_,t,g⟩ := collect_one (P:=P) (u i).proof (u i).rates a (u i).pos w (u i).small
      exact ⟨_,t,fun _ => g⟩
    exact ⟨P.B,Edge.Through.refl _ _ _,fun e => False.elim (w e)⟩
  choose F g d using h
  have v : Tendsto (fun i => root (u i).height) atTop (𝓝 0) := tends.comp e
  have l : Tendsto (fun i => root (u i).height) cofinite (𝓝 0) := by
    rwa [Nat.cofinite_eq_atTop]
  have a₀ (i : ℕ) : root (u i).height ≤ 1 :=
    root_one ((u i).gate.pos _) ((u i).gate.small.small 0 (Nat.zero_le _)).unit
  obtain ⟨C,hC,_,b⟩ := Edge.collect P.budget l a₀ g
  refine ⟨C ⊔ envelope ι R p k,hC.sup _,le_sup_right,?_⟩
  filter_upwards [v.eventually_le_const P.positive] with i hi
  exact extend (d i hi) ((b i).trans le_sup_left) (hC.sup _)

theorem batch (P : Triangle.Plan ι p t k R) (a : k<t)
    (e : Tendsto (fun i => (u i).height) atTop (𝓝 0)) :
    ∃ B, Edge.NN B ∧ ∀ᶠ i in atTop, (u i).Chosen P.M B := by
  obtain ⟨C,h,b,g⟩ := collective P a e
  obtain ⟨δ,p₀,p₁⟩ := Localize.threshold ι (increase R C) p t
  refine ⟨C,h,?_⟩
  filter_upwards [g,(tends.comp e).eventually_le_const p₀] with i f u₀
  exact (u i).materialize f b (p₁.lower u₀ (root_nn ((u i).gate.pos _)))

end HaefligerThurston.Sheets.Adjust
