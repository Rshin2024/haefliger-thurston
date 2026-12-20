import FourierEdgeSquare
/-!
# Joint norm bounds and support on the same two straightening triangles
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

variable {u v : Point 1→Lifts ι}



lemma quiet_of (e : d*A 1≤1/2) (x : Graph.Controlled d A u) : Quiet u :=
  fun t => (x.slice t 1).trans e

lemma controlled_change (e : A≤B) (hd : 0≤d)
    {u : Point n→Lifts ι} (x : Graph.Controlled d A u) : Graph.Controlled d B u :=
  Gauge.Extension.mono x hd e

lemma layer_control (x : Graph.Controlled d A u) (y : Graph.Controlled d A v)
    (b : Bool) : Graph.Controlled d A (layers u v b) := by cases b;exact x;exact y

lemma layer_fixed (e : ∀ t, Fixed E (u t)) (f : ∀ t, Fixed E (v t)) (b : Bool) :
    ∀ t, Fixed E (layers u v b t) := by cases b;exact e;exact f

def crossCost (A : ℕ→ℝ) := Graph.cost A (Graph.restriction 2)
lemma cross_nn (h : NN A) : NN (crossCost A) :=
  Graph.cost_nn h (Graph.restriction_nn _)

variable [Nonempty ι]

lemma square_bound (x : Graph.Controlled d A u) (y : Graph.Controlled d A v)
    (e : ∀ t, Fixed E (u t)) (f : ∀ t, Fixed E (v t)) (ha : NN A)
    (l : d*A 1≤1/2) (w : Ready d (crossCost A)) (a : Fin 3→Point 1) (b : Fin 3→Bool) :
    Graph.Marked E d (triCost (crossCost A)) 2 (plot (square u v a b)) := by
  have he := controlled_blend (y:=fun i => layers u v (b i) ∘ bary a)
    (fun i => (layer_control x y _).pull a) w.low
  refine own (by decide) he (fun t => ?_) (mix_nn 2 (cross_nn ha)) w.lower w.upper w.mix
  exact fixed (a:=fun i => layers u v (b i) (bary a t))
    (fun i => quiet_of l (layer_control x y _) _) (fun i => layer_fixed e f _ _) t

theorem straighten (x : Graph.Controlled d A u) (y : Graph.Controlled d A v)
    (e : ∀ t, Fixed E (u t)) (f : ∀ t, Fixed E (v t)) (ha : NN A)
    (l : d*A 1≤1/2) (w : Ready d (crossCost A))
    (h₀ : u (corner 0)=v (corner 0)) (h₁ : u (corner 1)=v (corner 1)) :
    Fills E d (triCost (crossCost A)) 2 (plot u-plot v) :=
  ⟨_,(Terms.single (square_bound x y e f ha l w
       ![corner 0,corner 1,corner 1] ![false,false,true])).sub
      (Terms.single (square_bound x y e f ha l w
       ![corner 0,corner 0,corner 1] ![false,true,true])),
    square_face (quiet_of l x) (quiet_of l y) h₀ h₁⟩

theorem line_control (x : Bound d A g) (e : Fixed E g) (ha : NN A)
    (hd : 0≤d) (l : d*A 1≤1/2) :
    Graph.Controlled d (mixCost 1 A) (line g) ∧ ∀ t, Fixed E (line g t) :=
  ⟨affine_control (pairwise (P:=Bound d A) (Bound.one hd ha) x) l,
    fixed (pairwise (P:=fun a : Lifts ι => torusGauge a 1≤1/2) (zero_small _) ((x 1).trans l))
      (pairwise (P:=Fixed E) (Fixed.one _) e)⟩


end HaefligerThurston.Fourier.Edge
