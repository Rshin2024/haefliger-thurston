import ChainAction

/-! The number of shuffles is bounded by a binomial coefficient, and
they all transport both marked plots along the same actor. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

variable {E V : Set (Graph.Ω ι)}
    {U T : Model ι (Fin (n+1))}

variable [DecidableEq ι]

theorem act_marked (b : Actor ε R S d n y) (u : Marked E d A m z)
    (e : Suitable d A) (j : Allows ε E V) :
    Terms (Marked V d (actionCost ι R (faceCost A (n+m)) (n+m)) (n+m))
      ((n+m).choose n) ((Diagram.vertical (Graph.act ι)).act y z) := by
  obtain ⟨G,a,rfl⟩ := b
  obtain ⟨F,H,w,rfl⟩ := u
  rw [act_pair]
  have t := pair_count (S:=Set.univ) (T:=Set.univ) (Graph.whole n) (Graph.whole m)
    n m List.length_ofFn List.length_ofFn (fun _ _ => trivial) (fun _ _ => trivial)
  apply t.change
  rintro _ ⟨l,hl,_,rfl⟩
  obtain ⟨f,rfl⟩ := Gauge.list_of_length hl
  exact ⟨_,_,combined a w e j f,(mark_pull f).symm⟩

omit [DecidableEq ι] in
lemma action_nn (ι : Type) [Fintype ι] (R : Gauge.Rates) (b : ∀ r, 0≤B r) (n r : ℕ) :
    0≤actionCost ι R B n r := by
  exact Gauge.price_nn (combined_nn R b _ _) (add_nonneg (Gauge.reverse_nn ι R (r+1)) zero_le_one) r

end HaefligerThurston.Localize
