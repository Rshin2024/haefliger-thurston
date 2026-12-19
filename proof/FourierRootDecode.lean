import FourierRootSheet
/-!
# Every ordered face of the compact input decodes to its genuine Euclidean restriction
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open Placement.Linear (ordinary linearMap)
open Placement.Linear.Model (gen red)
variable {F : Graph.Model ι (Fin (n+1))} {v : Point n→Pieces ι}
    {x : Plot (Space ι) n} (L : Space ι ≃L[ℝ] Space ι)

lemma paint_pull (F : Graph.Model ι (Fin (n+1))) (w : Fin (m+1)→Fin (n+1)) :
    (Sheets.primaryPaint F).pull w=Sheets.primaryPaint (F.pull w) := by
  apply Diagram.Family.ext
  · funext i c
    dsimp [Sheets.primaryPaint,Sheets.combine,Diagram.Family.pull]
    split <;> rfl
  funext t c
  dsimp [Sheets.primaryPaint,Sheets.combine,Diagram.Family.pull]
  split <;> rfl

lemma read_face (e : ∀ t, Graph.sample F id t=inclusion ι (v t))
    (h : ∀ s t, SmallLift (AffinePlot.Sheets.extend (v s*(v t)⁻¹)))
    (b : ∀ t, (v t).val=x.val t) (w : Fin (m+1)→Fin (n+1)) :
    Slot.Develop.decode (primary ι) L ((Sheets.primaryPaint F).pull w) =
      (FiniteSlot.ofCompact (Placement.Linear.changed L x)).pull (corner ∘ w) := by
  rw [paint_pull]
  let z := bary (corner ∘ w)
  let y := fun t => Slot.push L (v (z t)).val.val
  have c (t : Point m) : Graph.sample (F.pull w) id t=inclusion ι (v (z t)) :=
    (congrFun (Graph.sample_map F id w) t).trans (e _)
  apply Vertical.OnPaint.decode (w:=y)
  · intro t
    rw [FiniteSlot.Plot.pull_apply]
    have p : y t=(FiniteSlot.ofCompact (Placement.Linear.changed L x)).val (bary (corner ∘ w) t) :=
      by unfold y;rw [b];rfl
    rw [p]
    have q : y (AffinePlot.last m) =
        (FiniteSlot.ofCompact (Placement.Linear.changed L x)).val ((corner ∘ w) (Fin.last m)) :=
      by unfold y z;rw [AffinePlot.last,bary_corner,b];rfl
    rw [q]
  intro t p
  rw [Slot.Develop.value,primary_paste (v:=v ∘ z) c (fun _ _ => h _ _)]
  change L (((v (z t)).val.val) (((v (z (corner 0))).val.val).symm
    (L.symm (L (((v (z (corner 0))).val.val) (L.symm p))))))=
    L (((v (z t)).val.val) (L.symm p))
  rw [ContinuousLinearEquiv.symm_apply_apply,Equiv.symm_apply_apply]

def readAt (L : Space ι ≃L[ℝ] Space ι) :=
  (_root_.HaefligerThurston.Vertical.project (FiniteSlot.model (Space ι))).comp
    ((Receipt.embed (Space ι)).linear.comp (linearMap L).linear)

lemma read_primary (e : ∀ t, Graph.sample F id t=inclusion ι (v t))
    (h : ∀ s t, SmallLift (AffinePlot.Sheets.extend (v s*(v t)⁻¹)))
    (b : ∀ t, (v t).val=x.val t) :
    Slot.Develop.read (primary ι) L (Graph.Color.realize (Sheets.primaryPaint F)) =
      readAt L (gen (M:=ordinary (Space ι)) x) := by
  rw [readAt,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    Placement.Linear.Model.Map.linear_gen,Placement.Linear.Model.Map.linear_gen]
  exact Vertical.OnPaint.read (FiniteSlot.ofCompact (Placement.Linear.changed L x))
    (fun _ => read_face L e h b)


end HaefligerThurston.Fourier.Root
