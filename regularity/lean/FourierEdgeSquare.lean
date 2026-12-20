import FourierEdgeLinear
/-!
# The two genuine ordered triangles in the affine straightening prism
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

def layers (u v : Point 1→Lifts ι) (b : Bool) := if b then v else u

def square (u v : Point 1→Lifts ι) (a : Fin (n+1)→Point 1) (b : Fin (n+1)→Bool) (t : Point n) :=
  blend (fun i => layers u v (b i) (bary a t)) t

def low (u v : Point 1→Lifts ι) := square u v ![corner 0,corner 1,corner 1] ![false,false,true]
def high (u v : Point 1→Lifts ι) := square u v ![corner 0,corner 0,corner 1] ![false,true,true]

lemma point (u v : Point 1→Lifts ι) (i : Fin 2) (h : u (corner i)=v (corner i)) :
    square u v ![corner i,corner i] ![false,true] = fun _ => v (corner i) := by
  funext t
  have e : (![corner i,corner i] : Fin 2→Point 1)=fun _ => corner i :=
    funext (fun j => by fin_cases j <;> rfl)
  have b : bary (fun _:Fin 2 => corner i) t = corner i := Subtype.ext (mix_const _ t)
  have y : (fun j : Fin 2 => layers u v (![false,true] j) (corner i))=fun _ => v (corner i) := by
    funext j;fin_cases j
    · exact h
    · rfl
  rw [square,e,b,y,same]

lemma level (u v : Point 1→Lifts ι) (b : Bool) :
    square u v ![corner 0,corner 1] ![b,b]=layers u v b := by
  have e : (![corner 0,corner 1] : Fin 2→Point 1)=corner := by funext i;fin_cases i <;> rfl
  have a : (![b,b] : Fin 2→Bool)=fun _ => b := by funext i;fin_cases i <;> rfl
  funext t
  rw [square,e,a,bary_identity,same]

def Quiet (u : Point 1→Lifts ι) := ∀ t, torusGauge (u t) 1≤1/2

lemma Quiet.layers (x : Quiet u) (y : Quiet v) (b : Bool) :
    Quiet (layers u v b) := by cases b;exact x;exact y

variable [Nonempty ι]

lemma cross (a : Fin 3→Point 1) (b : Fin 3→Bool) (x : Quiet u) (y : Quiet v) (i j : Fin 3) :
    square u v a b ∘ side i j = square u v ![a i,a j] ![b i,b j] := by
  let f := (![i,j] : Fin 2→Fin 3)
  have e : side i j=bary (corner ∘ f) := by
    apply congrArg bary
    funext t;fin_cases t <;> rfl
  have a' : (fun r => bary a ((corner ∘ f) r))=![a i,a j] := by
    funext r
    rw [Function.comp_apply,bary_corner];fin_cases r <;> rfl
  have b' : b ∘ f=![b i,b j] := by funext r;fin_cases r <;> rfl
  funext t
  rw [Function.comp_apply,e,square,square]
  have q := pull (a:=fun l => layers u v (b l) (bary a (bary (corner ∘ f) t)))
    (fun l => x.layers y _ _) f t
  rw [q,bary_comp,a',←b']
  rfl

theorem square_face (x : Quiet u) (y : Quiet v)
    (e : u (corner 0)=v (corner 0)) (f : u (corner 1)=v (corner 1)) :
    Diagram.face _ (plot (low u v)-plot (high u v))=plot u-plot v := by
  rw [map_sub,plot_boundary,plot_boundary,low,high]
  simp only [cross _ _ x y]
  change plot (square u v ![corner 1,corner 1] ![false,true]) - _ +
    plot (square u v ![corner 0,corner 1] ![false,false]) -
    (plot (square u v ![corner 0,corner 1] ![true,true]) - _ +
      plot (square u v ![corner 0,corner 0] ![false,true]))=_
  rw [point _ _ _ f,point _ _ _ e,level,level,plot_constant _ (by decide),plot_constant _ (by decide)]
  change 0 - plot (square u v ![corner 0,corner 1] ![false,true]) + plot u -
    (plot v - plot (square u v ![corner 0,corner 1] ![false,true]) + 0)=_
  abel


end HaefligerThurston.Fourier.Edge
