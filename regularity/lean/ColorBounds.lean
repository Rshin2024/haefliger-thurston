import ColorSplit

/-! Relative support and uniform smooth estimates for a pair in
one exterior class. No dependence on the number of labels. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}

open AffinePlot.Sheets

structure Ready (ε d : ℝ) (A : ℕ→ℝ) : Prop where
  bound : Edge.NN A
  pos : 0<ε
  low : 0≤d
  unit : d≤1
  close : d*A 1≤1/4
  tiny : d*A 1≤ε/3
  product : d*Edge.normalCost A 1≤1/2
  joined : d*Edge.joinedCost A 1≤1/2

open Filter
open scoped Topology
lemma eventually_ready (h : Edge.NN A) (e : 0<ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Ready ε d A := by
  filter_upwards [Edge.positive,Edge.unit,Edge.paid (A 1) (by norm_num : (0:ℝ)<1/4),
    Edge.paid (A 1) (by positivity : 0<ε/3),
    Edge.paid (Edge.normalCost A 1) (by norm_num : (0:ℝ)<1/2),
    Edge.paid (Edge.joinedCost A 1) (by norm_num : (0:ℝ)<1/2)] with d hd u c t p j
  exact ⟨h,e,hd.le,u,c,t,p,j⟩

def triangleCost (A : ℕ → ℝ) := Edge.normalCost (Edge.joinedCost A)
def smallCost (A : ℕ → ℝ) := Edge.normalCost (Edge.normalCost A)

lemma triangle_nn (a : Edge.NN A) : Edge.NN (triangleCost A) :=
  Edge.normal_nn (Edge.joined_nn a)

lemma small_nn (a : Edge.NN A) : Edge.NN (smallCost A) :=
  Edge.normal_nn (Edge.normal_nn a)

def part (p q : Point 1 → Actual ι) (t : Point 1) :=
  normalizeAt p t * (normalizeAt q t)⁻¹

lemma part_view {p q : Point 1 → Actual ι} {u v : Point 1 → AffinePlot.Sheets.Lifts ι}
    (a : ∀ t, (torus ι).ρ (u t) = normalizeAt p t)
    (b : ∀ t, (torus ι).ρ (v t) = normalizeAt q t) :
    part p q = Edge.view (Edge.ratio u v) := by
  funext t
  rw [part,Edge.view,Edge.ratio,map_mul,map_inv,a,b]

lemma blend_view {p q : Point 1 → Actual ι} {u v : Point 1 → AffinePlot.Sheets.Lifts ι}
    (a : ∀ t, (torus ι).ρ (u t) = normalizeAt p t)
    (b : ∀ t, (torus ι).ρ (v t) = normalizeAt q t) :
    blend (normalizeAt p) (normalizeAt q) = Edge.view (Edge.joined u v) := by
  funext t
  dsimp only [blend,Edge.view,Edge.joined,Edge.ratio]
  rw [map_mul,map_mul,map_inv,a,b,b]

end HaefligerThurston.Sheets.Triangle
