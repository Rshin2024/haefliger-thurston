import DiagramMeasured

/-! Simultaneous width and label control on the diagram operators.
All numeric increases are fixed functions of the height cutoff. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Wall Wall.Pool Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {I J G A : Type} [Group G] [Monoid A] {π : G →* A}
    {s : Style π} {C : Cluster G} {h : I → ℕ} {l : J → ℕ}
    {p M k m n r : ℕ} {S : Set I} {T : Set J} {x : Tensor.Col I G}
    {u : Matrix (Wall.Tuples.shape G) h} {v : Matrix (Wall.Tuples.shape G) l}


def stageRate (p : ℕ) := stageCost (p+1) (p+1)
def mapRate (p : ℕ) := growthCost (p+1) (stageRate p) p (p+1)
def diagramRate (p : ℕ) :=
  let d := stageRate p
  let r := mapRate p
  p+1+d+r+cycleCost d p+linkCost d r p

namespace Control
variable (c : Control s C) (a : Measured C S p M u) (b : Measured C T p M v)
    {f : Arrow u v}

lemma rows (a : Measured C S p M u) :
    (c.pool (poly M)).rows a.labels (liftModule s u).row (stageRate p) :=
  (c.cover _).lift_rows a.rows

lemma maps (d : Seen C S T M f) :
    (c.pool (poly M)).sends a.labels b.labels (liftMap s f).row (mapRate p) :=
  (c.cover _).lift_map (a.arrows b d) (c.rows a) (c.rows b)

def result (c : Control s C) (S : Set I) (M p : ℕ) (x : I →₀ Chains π) :=
  Terms (fun z => ∃ i a, i ∈ S ∧ c.atom (poly M) (diagramRate p) a ∧ z=Finsupp.single i a)
    (Wall.Tuples.allowance M (diagramRate p)) x

lemma output {x : I →₀ Chains π} (e : k ≤ diagramRate p)
    (z : (c.pool (poly M)).packet a.labels k x) : c.result S M p x :=
  widen e z

include a in
lemma result_row (i : I) (w : i ∈ S) : c.result S M p ((liftModule s u).row i) :=
  c.output a (by dsimp [diagramRate];omega) (c.rows a 0 i w)

include a b in
lemma result_arrow (d : Seen C S T M f) (i : I) (w : i ∈ S) :
    c.result T M p ((liftMap s f).row i) :=
  c.output b (by dsimp [diagramRate];omega) (c.maps a b d 0 i w)

end Control
end HaefligerThurston.Diagram
