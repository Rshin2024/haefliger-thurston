import FourierEdgeFactor
/-!
# Reading any actual simplex, with exact face and right-translation identities
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

variable {p q : Point n→Actual ι} {X : Type}

def model (p : Point n→Actual ι) : Graph.Model ι (Fin (n+1)) where
  vertex i := p (corner i)
  value t := p (Graph.coordinates t)
  valid _ := congrArg p (Graph.coords_corner _)

def item (p : Point n→Actual ι) :=
  Diagram.trace (Localize.actual (model p)) (simplex (Graph.whole n))

lemma sample (p : Point n→Actual ι) : Graph.sample (model p) id=p := by
  funext t
  apply congrArg p
  apply Subtype.ext
  funext i
  simp [Graph.coordinates,Graph.coeff,Diagram.Bary.ofWeights]

lemma recover (F : Graph.Model ι (Fin (n+1))) :
    model (Graph.sample F id)=F := by
  apply Diagram.Family.ext
  · funext i
    change F.value (Diagram.Bary.ofWeights id (corner i))=_
    have h := Graph.restore (Diagram.Bary.atPoint i)
    rw [Graph.coords_corner] at h
    rw [h];exact F.valid i
  · funext w
    change F.value (Diagram.Bary.ofWeights id (Graph.coordinates w))=_
    rw [Graph.restore]

lemma item_sample (F : Graph.Model ι (Fin (n+1))) :
    item (Graph.sample F id)=Diagram.trace (Localize.actual F) (simplex (Graph.whole n)) := by
  rw [item,recover]

lemma translated (p : Point n→Actual ι) (g : Actual ι) :
    item (fun t => p t*g)=item p := by
  have e : model (fun t => p t*g)=(model p).move g := rfl
  rw [item,e,Localize.actual,Diagram.Grid.move_send,Diagram.trace_move];rfl

lemma normalized (p : Point n→Actual ι) : item (Graph.normalizeAt p)=item p :=
  translated _ _

lemma constant (v : Actual ι) (hn : 0<n) :
    item (fun _:Point n => v)=0 := by
  have e : model (fun _:Point n => v)=
      Diagram.Family.point (Diagram.Grid.model (Actual ι)) (Fin (n+1)) v := rfl
  rw [item,e]
  exact Localize.constant_term _ v (by rw [Graph.whole,Diagram.whole,List.length_ofFn];omega)

lemma restrict (p : Point n→Actual ι) (v : Fin (m+1)→Fin (n+1)) :
    item (p ∘ bary (corner ∘ v)) =
      Diagram.trace (Localize.actual (model p)) (simplex (List.ofFn v)) := by
  have eq : Graph.sample ((model p).pull v) id = p ∘ bary (corner ∘ v) :=
    (Graph.sample_map (model p) id v).trans (by rw [sample])
  rw [←eq,item_sample]
  have h : Localize.actual ((model p).pull v)=(Localize.actual (model p)).pull v := rfl
  rw [h,Diagram.trace_pull,induced_simplex,Graph.whole,Diagram.whole,List.map_ofFn,Function.comp_id]

def side (i j : Fin 3) : Point 1→Point 2 := bary ![corner i,corner j]

lemma side_item (p : Point 2→Actual ι) (i j : Fin 3) :
    item (p ∘ side i j)=Diagram.trace (Localize.actual (model p)) (simplex [i,j]) := by
  have e : (![corner i,corner j] : Fin 2→Point 2) = corner ∘ ![i,j] := by
    funext k;fin_cases k <;> rfl
  rw [side,e,restrict]
  rfl

lemma boundary (p : Point 2→Actual ι) :
    Diagram.face _ (item p) =
      item (p ∘ side 1 2) - item (p ∘ side 0 2) + item (p ∘ side 0 1) := by
  rw [side_item,side_item,side_item,item,Diagram.face_trace]
  change Diagram.trace _ (Tuples.d _ (simplex [(0:Fin 3),1,2]))=_
  rw [simplex,d_q,boundary_word]
  simp only [faces_cons,faces_nil,map_zero,sub_zero,map_sub,prepend_word,simplex]
  abel


end HaefligerThurston.Fourier.Edge
