import AdjustRoot

/-! The compact-difference kernel has no degree-zero coefficients. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} {g : Point n → AffinePlot.Sheets.Lifts ι}
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}

lemma point {κ : Type} (f : Palette ι κ (Fin 1)) :
    Color.realize f = Diagram.orbit (Color.base ι κ) 1 := by
  let H := (Diagram.Grid.inclusion (Color.base ι κ)).send f
  let g := H.vertex 0
  change Diagram.trace H _ = _
  have u := Diagram.trace_pull (Diagram.Family.point (Color.base ι κ) Unit g)
    (fun _ : Fin 1 => ()) (simplex (Graph.whole 0))
  rw [Diagram.Family.point_pull,induced_simplex,show (Graph.whole 0).map (fun _ => ()) = [()] by
    rw [Graph.whole,Diagram.whole,List.map_ofFn,List.ofFn_succ,List.ofFn_zero]] at u
  rw [Diagram.Family.trivial H 0]
  refine u.trans ?_
  change Diagram.orbit _ (Diagram.vertex _ g) = _
  exact (congrArg _ (one_mul _).symm).trans (Diagram.orbit_same 1 g)

variable [Nonempty ι]

lemma bottom {V : Markers ι p} (u : Terms (Eligible D k j V 0) r y)
    (h : memberOf l y) : y=0 := by
  let a := Classical.arbitrary (Other ι)
  let f : Bundle ι →+ Bundle ι := (restrictTo ι (fun _ : Set ι => a)).comp (forget ι)
  have eq : f y = y := by
    apply sub_eq_zero.mp
    change (f-AddMonoidHom.id (Bundle ι)) y = 0
    apply AddMonoidHom.mem_ker.mp
    apply u.mem
    rintro _ ⟨F,h,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_zero]
    dsimp only [f,forget]
    rw [AddMonoidHom.comp_apply,restrict_realize,restrict_realize,point,point]
  exact eq.symm.trans (by rw [show f y = restrictTo ι (fun _ : Set ι => a) (forget ι y) from rfl,
    h.1,map_zero])

end HaefligerThurston.Sheets.Adjust
