import ValueStrip

/-! Embedding and recovery for fixed reference frames. -/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Smooth Motion ThinArray Fourier.Vertical
open Placement.Linear (ordinary changed linearMap slots family)
open Placement.Linear.Model
open AffinePlot (Plot)
open Filter Real
open scoped Classical RealInnerProductSpace
variable {ι I F : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n p : ℕ} {a : Weight I} {X : Stage ι I}
  (e : Space ι ≃L[ℝ] ℝ × F)

variable {d : X.allowed} {w : Witness a}

open Refinement Assembly

lemma fixed_label (u : X.reserved=∅) (h : Points e d) (v : Simplex a ℝ F n) :
    write (uniform e I) ((slots a ℝ F).eval (red (M:=family a ℝ F) v)) ∈ (X.directionSlots a d).Q.chain n := by
  obtain ⟨x,b,t⟩ := fixed_admit e u h v
  refine ⟨red (M:=X.modelOf a) x,(X.directionTest a d).source_red b,?_⟩
  funext i
  change (X.full a).evaluate (red (M:=X.modelOf a) x) i=_
  rw [Receipt.recover_slot _ i _ (t i),write_val]
  change _=(Receipt.embed _).linear ((linearMap _).linear
    ((Placement.Linear.evaluate a ℝ F i).linear (red (M:=family a ℝ F) v)))
  rw [(Placement.Linear.evaluate a ℝ F i).linear_red,(linearMap ((uniform e I).frame i).symm).linear_red]
  rfl

lemma fixed_grade (u : X.reserved=∅) (h : Points e d)
    {z : I→(ordinary (ℝ × F)).A} (k : z∈(slots a ℝ F).Q.chain n) :
    write (uniform e I) z∈(X.directionSlots a d).Q.chain n := by
  obtain ⟨v,b,rfl⟩ := k
  apply map_of_span (f:=(write (uniform e I)).comp (slots a ℝ F).eval) _ b
  rintro _ ⟨v,rfl⟩
  exact fixed_label e u h v

def fixed_enter (a : Weight I) (u : X.reserved=∅) (h : Points e d) :
    ChainMap (slots a ℝ F).Q (X.directionSlots a d).Q where
  f := write (uniform e I)
  grade _ _ k := fixed_grade e u h k
  commute _ z _ := by
    funext i
    change (FiniteSlot.model (Space ι)).d (write (uniform e I) z i) =
      (Receipt.embed _).linear ((linearMap e.symm).linear ((ordinary (ℝ × F)).d (z i)))
    rw [write_val,Map.commute,Map.commute]
    rfl

end HaefligerThurston.Fourier.Root
