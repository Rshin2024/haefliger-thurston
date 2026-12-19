import ReceiptNarrow

/-! Inclusion of the compact plots in all finite observations. The
left inverse will only be applied to chains in its image. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped Classical ContDiff RealInnerProductSpace
open Smooth Fourier Fourier.Slot Fourier.Vertical Motion
open Placement.Linear (ordinary linearMap changed slots family readSlots)
variable {ι I F : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y : Stage ι I} {q q' : Charts I (Space ι) F}
  {a : Weight I} {n p r : ℕ} {u : X.allowed}

open Placement.Linear.Model
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def embed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Placement.Linear.Model.Map (ordinary E) (FiniteSlot.model E) where
  f := FiniteSlot.ofCompact
  based _ := FiniteSlot.Plot.ext (fun t => congrArg Subtype.val (constant_value t))
  pull _ _ := rfl

def undo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (FiniteSlot.model E).A →+ (ordinary E).A := by
  letI : ∀ n, Nonempty (AffinePlot.Plot E n) := fun n => ⟨AffinePlot.Plot.constant⟩
  exact extend (fun _ x => gen (M:=ordinary E) (Function.invFun FiniteSlot.ofCompact x))

lemma recover (z : (ordinary E).A) : undo E ((embed E).linear z) = z := by
  apply on_gen (f:=(undo E).comp (embed E).linear) (g:=AddMonoidHom.id _)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,undo,extend_gen,AddMonoidHom.id_apply]
  let : Nonempty (AffinePlot.Plot E k) := ⟨AffinePlot.Plot.constant⟩
  exact congrArg (gen (M:=ordinary E)) (Function.leftInverse_invFun FiniteSlot.Interior.of_injective x)

lemma recover_slot (x : X.Entry a n) (i : I) (f : AffinePlot.Plot (Space ι) n)
    (g : FiniteSlot.ofCompact f = x.slot i) :
    (X.full a).evaluate (red (M:=X.modelOf a) x) i =
      (embed (Space ι)).linear (red (M:=ordinary (Space ι)) f) := by
  change ((X.full a).atSlot i).linear (red _) = _
  rw [Map.linear_red,Map.linear_red]
  exact congrArg (red (M:=FiniteSlot.model (Space ι))) g.symm

lemma within {z : I → (FiniteSlot.model (Space ι)).A}
    (hz : z ∈ (X.directionSlots a u).Q.chain n) (i : I) :
    z i ∈ (embed (Space ι)).linear.range := by
  obtain ⟨v,hv,rfl⟩ := hz
  change v ∈ (X.directionTest a u).source.fit n at hv
  rw [FiniteSlot.Test.source_span] at hv
  change ((X.full a).atSlot i).linear v ∈ _
  apply Refinement.map_of_span _ hv
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨f,g⟩ := FiniteSlot.Interior.lift
    (U:=X.room.total) ⟨x.slot i,((X.direction_iff a u x).mp hx).2 i⟩
  exact ⟨_,(recover_slot x i f g).symm⟩

lemma restored {z : I → (FiniteSlot.model (Space ι)).A}
    (hz : z ∈ (X.directionSlots a u).Q.chain n) (i : I) :
    (embed (Space ι)).linear (undo (Space ι) (z i)) = z i := by
  obtain ⟨v,hv⟩ := within hz i
  rw [←hv,recover]

end HaefligerThurston.Receipt
