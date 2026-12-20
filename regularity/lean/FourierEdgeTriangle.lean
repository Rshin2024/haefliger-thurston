import FourierEdgeBlend
/-!
# The exact multiplication triangle in the genuine normalized torus group
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

def line (g : Lifts ι) := blend ![1,g]
def edge (g : Lifts ι) := plot (line g)
def triangle (g h : Lifts ι) := plot (blend ![1,h,g*h])

lemma line_one (ι : Type) [Fintype ι] : edge (1:Lifts ι)=0 := by
  have h : line (1:Lifts ι)=(fun _ => 1) := by
    have e : (![1,1] : Fin 2→Lifts ι) = fun _ => 1 := by funext i;fin_cases i <;> rfl
    rw [line,e];exact funext (fun _ => same _ _)
  rw [edge,h];exact plot_constant _ (by decide)

lemma pairwise {P : Lifts ι→Prop} (u : P 1) (a : P g) :
    ∀ i, P (![1,g] i) := by intro i;fin_cases i <;> assumption

lemma triple {P : Lifts ι→Prop} (u : P 1) (a : P h) (b : P (g*h)) :
    ∀ i, P (![1,h,g*h] i) := by intro i;fin_cases i <;> assumption

lemma zero_small (ι : Type) [Fintype ι] : torusGauge (1:Lifts ι) 1≤1/2 :=
  (Bound.one (A:=fun _ => 0) (ι:=ι) zero_le_one (fun _ => le_rfl) 1).trans (by norm_num)

variable [Nonempty ι]

lemma side_blend {a : Fin 3→Lifts ι} (h : ∀ i, torusGauge (a i) 1≤1/2) (i j : Fin 3) :
    blend a ∘ side i j = blend ![a i,a j] := by
  have e : (![corner i,corner j] : Fin 2→Point 2)=corner ∘ ![i,j] := by
    funext k;fin_cases k <;> rfl
  have u : a ∘ ![i,j] = ![a i,a j] := by funext k;fin_cases k <;> rfl
  funext t
  rw [Function.comp_apply,side,e,pull h,u]

lemma line_right (hg : torusGauge g 1≤1/2) (h : Lifts ι) :
    plot (blend ![h,g*h])=edge g := by
  have c : ∀ i, torusGauge (![1,g] i) 1 ≤ 1/2 :=
    pairwise (P:=fun u : Lifts ι => torusGauge u 1≤1/2) (zero_small _) hg
  have a : (![h,g*h] : Fin 2→Lifts ι)=fun i => ![1,g] i * h := by
    funext i;fin_cases i
    · exact (one_mul h).symm
    · rfl
  have t : blend ![h,g*h]=fun t => line g t * h := by
    rw [a];exact funext (fun _ => right c _ _)
  rw [t,plot_right];rfl

theorem multiplication (hg : torusGauge g 1≤1/2) (hh : torusGauge h 1≤1/2)
    (hp : torusGauge (g*h) 1≤1/2) :
    Diagram.face _ (triangle g h)=edge g-edge (g*h)+edge h := by
  have u : ∀ i, torusGauge (![1,h,g*h] i) 1≤1/2 :=
    triple (P:=fun v : Lifts ι => torusGauge v 1≤1/2) (zero_small _) hh hp
  rw [triangle,plot_boundary,side_blend u,side_blend u,side_blend u]
  exact congrArg (fun z => z-edge (g*h)+edge h) (line_right hg h)

def triCost (A : ℕ→ℝ) := normalCost (mixCost 2 A)
lemma tri_nn (h : NN A) : NN (triCost A) := normal_nn (mix_nn 2 h)

structure Small (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (g : Lifts ι) : Prop where
  region : Fixed E g
  bound : Bound d A g

structure Ready (d : ℝ) (A : ℕ→ℝ) : Prop where
  nn : NN A
  lower : 0≤d
  upper : d≤1
  low : d*A 1≤1/2
  mix : d*mixCost 2 A 1≤1/2

theorem relation (l : Ready d A) (u : Small E d A g) (v : Small E d A h)
    (w : Small E d A (g*h)) :
    Fills E d (triCost A) 1 (edge g-edge (g*h)+edge h) := by
  have b : ∀ i, Bound d A (![1,h,g*h] i) :=
    triple (P:=Bound d A) (Bound.one l.lower l.nn) v.bound w.bound
  have f : ∀ i, Fixed E (![1,h,g*h] i) :=
    triple (P:=Fixed E) (Fixed.one _) v.region w.region
  exact Fills.single (own (by decide) (affine_control b l.low)
    (fixed (fun i => (b i 1).trans l.low) f) (mix_nn _ l.nn) l.lower l.upper l.mix)
    (multiplication ((u.bound 1).trans l.low) ((v.bound 1).trans l.low)
      ((w.bound 1).trans l.low))


end HaefligerThurston.Fourier.Edge
