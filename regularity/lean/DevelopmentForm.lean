import DevelopmentActor

/-! Conversion between closed simplices and barycentric families
of permutations. The parameter map here can be arbitrary. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

namespace Finite
open Diagram.Bary
open Placement.Linear.Model (gen red)
abbrev space (ι : Type) [Fintype ι] := FiniteSlot.model (Space ι)
abbrev Observation (ι : Type) [Fintype ι] := Orbit (principal ι)
abbrev Plot (ι : Type) [Fintype ι] := FiniteSlot.Plot (Space ι)

lemma coord (t : Point n) : Graph.coordinates (ofWeights id t) = t := by
  apply Subtype.ext
  funext i
  simp [Graph.coordinates,Graph.coeff,ofWeights]

lemma remap (v : Fin (m+1) → Fin (n+1)) (t : Bary (Fin (m+1))) :
    Graph.coordinates (t.map v) = bary (corner ∘ v) (Graph.coordinates t) := by
  conv_rhs => rw [←coord (bary _ _),Graph.bary_map]
  conv_lhs => rw [←Graph.restore t]
  rfl

def form (x : Point n → Equiv.Perm (Space ι)) : Family (principal ι) (Fin (n+1)) where
  vertex i := x (corner i)
  value t := x (Graph.coordinates t)
  valid i := by rw [Graph.coords_corner];rfl

lemma forms {F G : Family (principal ι) X} (h : ∀ t, F.value t = G.value t) : F = G := by
  apply Family.ext
  · funext i
    change principal ι _ = principal ι _
    rw [←F.valid,←G.valid,h]
  exact funext h

lemma form_pull (x : Point n → Equiv.Perm (Space ι)) (v : Fin (m+1) → Fin (n+1)) :
    (form x).pull v = form (x ∘ bary (corner ∘ v)) := by
  apply forms
  intro t
  exact congrArg x (remap v t)

lemma pull (x : Plot ι n) (v : Fin (m+1) → Fin (n+1)) :
    form (x.pull (corner ∘ v)).val =
    ((form x.val).pull v).move (x.val (corner (v (Fin.last m))))⁻¹ := by
  rw [form_pull]
  apply forms
  intro t
  exact x.pull_apply _ _

lemma recovered {F : Graph.Model ι (Fin (n+1))} {S : Set (Space ι)} {R : Gauge.Rates}
    {d : ℝ} {g : Point n → Lifts ι} (h : Paths.Offer.Actual S R d F g)
    (e : R.small ≤ 1/8) :
    raise ((Grid.inclusion (Graph.act ι)).send F) = form (fun t => (g t).val) :=
  forms (evaluation h e)

end Finite
end HaefligerThurston.Development
