import DevelopmentFrames

/-! All parameters in a shuffled cell are restored. The correction
at the final vertex is a single right translation on that cell. -/
noncomputable section
namespace HaefligerThurston.Development.Finite
open Smooth Fourier Fourier.Vertical AffinePlot
open Refinement Refinement.Tuples
open scoped Classical Diagram
open Placement.Linear.Model
variable {ι I J : Type} [Fintype ι] {n m r : ℕ}
    {X Y : Stage ι I} {Z : Stage ι J}
    {a : ThinArray.Weight I} {x : FinPlot ι n}
    {α β : ι → ℝ} (L : Space ι ≃L[ℝ] Space ι)

variable {L} {R : Space ι ≃L[ℝ] Space ι} {u : Actor a X Y r} {i : I}
  {g : Point r → Equiv.Perm (Space ι)}
open Diagram (trace)

lemma joined (g : Point r → Equiv.Perm (Space ι)) (y : FinPlot ι n)
    (v : Shift.path r n m) (t : Diagram.Bary (Fin (m+1))) :
    (((form g).join (form y.val)).pull v).value t =
      g (bary (corner ∘ (Prod.fst ∘ v)) (Graph.coordinates t)) *
        y.val (bary (corner ∘ (Prod.snd ∘ v)) (Graph.coordinates t)) := by
  change g (Graph.coordinates (t.map (Prod.fst ∘ v))) *
    y.val (Graph.coordinates (t.map (Prod.snd ∘ v))) = _
  rw [remap,remap]

lemma Frames.formula (h : Frames u i L R g) (x : FinPlot ι n) (v : Shift.path r n m) :
    ∃ c, form (linear R.symm (u.applyTo i (corner ∘ (Prod.fst ∘ v))
      (x.pull (corner ∘ (Prod.snd ∘ v))))).val =
      (((form g).join (form (linear L.symm x).val)).pull v).move c := by
  let j := v (Fin.last m)
  refine ⟨((linear L.symm x).val (corner j.2))⁻¹ * (g (corner j.1))⁻¹,?_⟩
  apply forms
  intro t
  change (linear R.symm _).val (Graph.coordinates t) =
    (((form g).join (form (linear L.symm x).val)).pull v).value t * _
  rw [h.applied,linear_pull,FiniteSlot.Plot.pull_apply,joined]
  simp only [Function.comp_apply,principal,MonoidHom.id_apply,mul_assoc,j]

variable [Nonempty ι]

lemma Frames.cell (h : Frames u i L R g) (k : Next Y Z)
    (e : Fits X x) (v : Shift.path r n m) :
    ∃ c, form (label R Y.anchor Z.anchor (Shift.cell u i e v)).val =
      (((form g).join (form (label L X.anchor Z.anchor x).val)).pull v).move c := by
  rw [label,Shift.cell,u.changeAcross i k e]
  exact h.formula _ _

lemma Frames.vector (h : Frames u i L R g) (k : Next Y Z)
    (e : Fits X x) (v : Shift.path r n m) :
    record R Y.anchor Z.anchor (gen (M:=space ι) (Shift.cell u i e v)) =
      trace ((form g).join (form (label L X.anchor Z.anchor x).val)) (simplex (List.ofFn v)) := by
  obtain ⟨c,d⟩ := h.cell k e v
  rw [record_gen,encode_gen,d,Diagram.trace_move,Diagram.trace_pull,induced_simplex,
    Graph.whole,Diagram.whole,List.map_ofFn,Function.comp_id]

end HaefligerThurston.Development.Finite
