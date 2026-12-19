import DevelopmentMatrix

/-! Smallness and the recovered parameter values on genuine actor names. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

open Paths
variable {d : ℝ} {S : Set (Space ι)} {R : Gauge.Rates}
    {F : Graph.Model ι (Fin (n+1))} {g : Point n → Lifts ι}

lemma covered (q : Offer.Actual S R d F g) (x : Bary (Fin (n+1))) :
    ((Grid.inclusion (Graph.act ι)).send F).value x = image (g (Graph.coordinates x)) := by
  rw [image,q.covers]
  unfold Graph.sample
  rw [Graph.restore]
  rfl

lemma small_actor (q : Offer.Actual S R d F g) (h : R.small ≤ 1/8) :
    small ((Grid.inclusion (Graph.act ι)).send F) :=
  fun t => ⟨_,(q.bounded _).small.trans h,(covered q t).symm⟩

lemma actor (q : Offer.Actual S R d F g) (h : R.small ≤ 1/8) :
    Graph.Color.draw F ∈ controlled ι :=
  AddSubgroup.subset_closure ⟨_,_,_,small_actor q h,rfl⟩

lemma evaluation (q : Offer.Actual S R d F g) (h : R.small ≤ 1/8) (x : Bary (Fin (n+1))) :
    (raise ((Grid.inclusion (Graph.act ι)).send F)).value x = (g (Graph.coordinates x)).val := by
  dsimp only [raise]
  rw [covered q,select_eq ((q.bounded _).short h)]

end HaefligerThurston.Development
