import AdjustScale

/-! A family of edge primitives with a single envelope, respecting
the prescribed constants whenever the given order is below the cap. -/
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

variable {P : Triangle.Plan ι p t k R}

theorem collect_one (u : Before C J₀ k b f) (e : D.rates=R) (g : k<t)
    (pos : ∀ j, 0<D.scale j) (a : root (D.scale 0) ≤ P.c)
    (v : Tendsto D.scale atTop (𝓝 0)) :
    ∃ F, Edge.NN F ∧ Edge.Through P.K F P.B (root (D.scale 0)) ∧ allowance C J₀ k P.M f F := by
  have h (i : ↥(upper Q)) : Triangle.Controlled (area C i.val k)
      (sizeAt D k (Q.stage i.val)) P.K P.B (Triangle.tariff (f (Q.stage i.val+1)) P.M)
      (J₀ i.val) (coeff Q i.val) := by
    have j := u.extract (Q.stage i.val+1) i.val
    rw [i.property.2,show p+1-p=1 by omega] at j
    exact P.lift e g _ _ _ _ _ j (u.marked _ _) _ (root_pos (pos _))
      ((cap _ _ _).trans a) (power (D.pos _)).symm
  unfold Triangle.Controlled at h
  choose F nn y z using h
  obtain ⟨G,p₁,p₂,b⟩ := Edge.collect P.budget (scale_tends Q k v)
    (fun i => cap D k (Q.stage i.val)) y
  refine ⟨G,p₁,p₂,fun i hi => ?_⟩
  exact (z ⟨i,hi⟩).larger Set.Subset.rfl (root_nn (D.pos _)) le_rfl (b _) p₁ le_rfl

lemma extend (u : allowance C J₀ k a f A) (e : A ≤ B) (h : Edge.NN B) :
    allowance C J₀ k a f B := fun i hi =>
  (u i hi).larger Set.Subset.rfl (root_nn (D.pos _)) le_rfl e h le_rfl

theorem apply_all (u : allowance C J₀ k a f B) (d : Change D D' k B) :
    ∃ w, Repair C J₀ k a f D' w := by
  choose x h using (fun i : ↥(upper Q) => u i.val i.property)
  let w (i : Q.Index) : Bundle ι := if e : i ∈ upper Q then x ⟨i,e⟩ else 0
  refine ⟨w,?_,?_⟩
  · intro i e
    exact dite_eq_right (show i ∉ upper Q from fun t => e t.2)
  · intro i e a
    let j : ↥(upper Q) := ⟨i,e,a⟩
    have t : w i=x j := dite_eq_left j.property
    rw [t]
    exact ⟨(h j).1.relax (fun _ y => d.adjust y),(h j).2⟩

end HaefligerThurston.Sheets.Adjust
