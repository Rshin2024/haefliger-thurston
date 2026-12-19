import FourierEdgeSupported
/-!
# The comparison triangle separating the two members of a marked edge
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



def rightAxis := (![corner 0,corner 0,corner 1] : Fin 3→Point 1)
def leftAxis := (![corner 0,corner 1,corner 1] : Fin 3→Point 1)

def ratio (u v : Point 1→Lifts ι) (t : Point 1) := u t * (v t)⁻¹
def joined (u v : Point 1→Lifts ι) (t : Point 2) :=
  ratio u v (bary rightAxis t) * v (bary leftAxis t)

lemma along (a : Fin 3→Point 1) (i j : Fin 3) (t : Point 1) :
    bary a (side i j t) = bary ![a i,a j] t := by
  rw [side,bary_comp]
  have e : (fun r : Fin 2 => bary a (![corner i,corner j] r))=![a i,a j] := by
    funext r;fin_cases r <;> exact bary_corner _ _
  rw [e]

lemma again (i : Fin 2) (t : Point 1) : bary ![corner i,corner i] t=corner i := by
  have h : (![corner i,corner i] : Fin 2→Point 1)=fun _ => corner i := by
    funext k;fin_cases k <;> rfl
  rw [h];exact Subtype.ext (mix_const _ _)

lemma full (t : Point 1) : bary ![corner 0,corner 1] t=t := by
  have h : (![corner 0,corner 1] : Fin 2→Point 1)=corner := by funext i;fin_cases i <;> rfl
  rw [h,bary_identity]

lemma top (u v : Point 1→Lifts ι) : joined u v ∘ side 1 2 =
    fun t => ratio u v t * v (corner 1) := by
  funext t
  rw [Function.comp_apply,joined,along,along]
  change ratio u v (bary ![corner 0,corner 1] t) * v (bary ![corner 1,corner 1] t)=_
  rw [full,again]

lemma diagonal (u v : Point 1→Lifts ι) : joined u v ∘ side 0 2=u := by
  funext t
  rw [Function.comp_apply,joined,along,along]
  change ratio u v (bary ![corner 0,corner 1] t)*v (bary ![corner 0,corner 1] t)=_
  rw [full,ratio,inv_mul_cancel_right]

lemma bottom (u v : Point 1→Lifts ι) (e : u (corner 0)=v (corner 0)) :
    joined u v ∘ side 0 1=v := by
  funext t
  rw [Function.comp_apply,joined,along,along]
  change ratio u v (bary ![corner 0,corner 0] t)*v (bary ![corner 0,corner 1] t)=_
  rw [full,again,ratio,e,mul_inv_cancel,one_mul]

lemma joined_face (e : u (corner 0)=v (corner 0)) :
    Diagram.face _ (plot (joined u v))=plot (ratio u v)-plot u+plot v := by
  rw [plot_boundary,top,plot_right,diagonal,bottom _ _ e]

lemma repeated (v : Point 1→Lifts ι) : plot (v ∘ bary leftAxis)=0 := by
  have e : leftAxis=corner ∘ (![0,1,1] : Fin 3→Fin 2) := by funext k;fin_cases k <;> rfl
  change item (view v ∘ bary leftAxis)=_
  rw [e,restrict]
  have f : List.ofFn (![0,1,1] : Fin 3→Fin 2)=[0,1,1] := rfl
  rw [f,simplex_degenerate (Degenerate.extend 0 (.repeated 1 [])),map_zero]


end HaefligerThurston.Fourier.Edge
