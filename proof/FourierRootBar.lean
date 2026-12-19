import FourierRootBlend
/-!
# Direct reading of every sufficiently close tuple through the torus and back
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
variable {v : Fin (n+1)→Pieces ι} {L : Space ι ≃L[ℝ] Space ι}


def named (ι : Type) [Fintype ι] : Bar (Actual ι) →+ Sheets.Bundle ι :=
  QuotientAddGroup.lift _ ((Sheets.focus ι).comp
    ((Diagram.orbit _).comp (Diagram.Torus.style ι).lift)) (by
      apply (AddSubgroup.closure_le _).mpr
      rintro z ⟨g,w,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      rw [map_sub,sub_eq_zero]
      change Sheets.focus ι (Diagram.orbit _ ((Diagram.Torus.style ι).lift ((translations _).op g w)))=_
      have t : (Diagram.Torus.style ι).lift (Tuples.product w (simplex [g])) =
          (Diagram.Torus.style ι).lift w * Diagram.vertex (Graph.act ι) g := Diagram.Torus.right.lift g w
      rw [←product_right,t,Diagram.orbit_same]
      rfl)

def readBar (L : Space ι≃L[ℝ]Space ι) := (Slot.Develop.read (primary ι) L).comp (named ι)

lemma reads (L : Space ι≃L[ℝ]Space ι) (z : Normal (Actual ι)) :
    readBar L ((translations _).q z)=
      Slot.Develop.read (primary ι) L (Paths.Run.sourceValue (x:=z)) := rfl

lemma named_tuple (h : Close (tuples v)) (b : tuples v (Fin.last n)=1) :
    named ι (bar (Tower.Light.inclusion ι ∘ v)) =
      Graph.Color.realize (Sheets.primaryPaint (letter h b)) := by
  rw [←Sheets.focused,letter_section h b,Gauge.sectionOf,Diagram.trace_pull,
    induced_simplex,Graph.whole,Diagram.whole,List.map_ofFn,Function.comp_id]
  rfl

theorem based_tuple (L : Space ι ≃L[ℝ] Space ι) (h : Close (tuples v))
    (b : tuples v (Fin.last n)=1) :
    readBar L (bar (Tower.Light.inclusion ι ∘ v)) =
      readAt L (gen (M:=ordinary (Space ι)) (affine (tuples v))) := by
  rw [readBar,AddMonoidHom.comp_apply,named_tuple h b]
  exact read_primary L (letter_sample h b) (short h b) (fun _ => rfl)

theorem tuple (L : Space ι ≃L[ℝ] Space ι) (h : Close (tuples v)) :
    readBar L (bar (Tower.Light.inclusion ι ∘ v)) =
      readAt L (gen (M:=ordinary (Space ι)) (affine (orient (tuples v)))) := by
  have p : Close (tuples (orient v)) := fun i j => by
    change Rapid.gauge (orient (tuples v) i * (orient (tuples v) j)⁻¹) 1 ≤ _
    rw [orient_ratio]
    exact h i j
  have b : tuples (orient v) (Fin.last n)=1 := orient_last (tuples v)
  have e : Tower.Light.inclusion ι ∘ orient v =
      fun i => (Tower.Light.inclusion ι ∘ v) i * Tower.Light.inclusion ι (v (Fin.last n))⁻¹ :=
    funext fun i => map_mul _ _ _
  have w := based_tuple L p b
  rw [e,bar_translate] at w
  exact w


end HaefligerThurston.Fourier.Root
