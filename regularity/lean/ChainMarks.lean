import ChainActors
import FourierGraphFaces

/-! Positive normalized terms are differences from the identity;
at zero degree all marked differences vanish. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

variable {E V : Set (Graph.Ω ι)}

lemma constant_term {K D : Type} [Monoid K] [Monoid D] (π : K →* D)
    (g : K) {l : List X} (e : 1<l.length) :
    Diagram.trace (Diagram.Family.point π X g) (simplex l) = 0 := by
  have a := Diagram.trace_pull (Diagram.Family.point π Unit g) (fun _ : X => ()) (simplex l)
  rw [Diagram.Family.point_pull,induced_simplex] at a
  rw [a]
  cases l with
  | nil => simp at e
  | cons x l =>
    cases l with
    | nil => simp at e
    | cons y l =>
      rw [List.map_cons,List.map_cons,simplex_degenerate (.repeated ..),map_zero]

lemma unit_smooth (hd : 0≤d) (hb : ∀ r,0≤A r) :
    Smooth d A (fun _ : Point n => (1 : Actual ι)) := by
  refine ⟨fun _ => 1,fun _ => map_one _,?_⟩
  unfold Graph.Controlled
  simp only [AffinePlot.Sheets.displacement,action_one,sub_self]
  exact Gauge.Extension.zero hd hb

lemma marked_grade (u : Marked E d A n z) : z ∈ Diagram.Orbit.grade (Graph.act ι) n := by
  obtain ⟨F,H,_,rfl⟩ := u
  rw [mark,AddMonoidHom.sub_apply]
  exact AddSubgroup.sub_mem _ (trace_grade _ List.length_ofFn) (trace_grade _ List.length_ofFn)

lemma zero_marked (u : Marked E d A 0 z) : z = 0 := by
  obtain ⟨F,H,_,rfl⟩ := u
  have c (F : Model ι (Fin 1)) : Diagram.trace (actual F) (simplex (Graph.whole 0)) =
      Diagram.orbit (Graph.act ι) 1 := by
    rw [Diagram.Family.trivial (actual F) 0]
    let g := (actual F).vertex 0
    have t := Diagram.trace_pull (Diagram.Family.point (Graph.act ι) Unit g)
      (fun _ : Fin 1 => ()) (simplex (Graph.whole 0))
    rw [Diagram.Family.point_pull,induced_simplex] at t
    refine t.trans ?_
    have l : (Graph.whole 0).map (fun _ => ()) = [()] := by
      rw [Graph.whole,Diagram.whole,List.map_ofFn,List.ofFn_succ,List.ofFn_zero]
    rw [l]
    change Diagram.orbit _ (Diagram.vertex _ g) = _
    exact (congrArg _ (one_mul _).symm).trans (Diagram.orbit_same 1 g)
  exact sub_eq_zero.mpr ((c F).trans (c H).symm)

lemma start_mark (u : Actor ε R S d n y) (e : 0<n) (hd : 0≤d) :
    Marked ∅ d (Gauge.normCost ι R n) n (Diagram.orbit _ y) := by
  obtain ⟨F,a,rfl⟩ := u
  obtain ⟨w,h,_⟩ := a n id
  let H := Diagram.Family.point (model (Actual ι)) (Fin (n+1)) 1
  refine ⟨F,H,⟨descend_model h rfl,?_,fun _ t => False.elim t⟩,?_⟩
  · have k : normalizeAt (sample H id) = fun _ => (1 : Actual ι) := by
      funext t; exact mul_inv_cancel _
    rw [k]
    exact unit_smooth hd (Gauge.norm_nn ι R n)
  · rw [mark,AddMonoidHom.sub_apply]
    have j : actual H = Diagram.Family.point (Graph.act ι) (Fin (n+1)) 1 := by
      apply Diagram.Family.ext <;> rfl
    rw [←show actual H = (inclusion (Graph.act ι)).send H from rfl,j,constant_term _ _
      (by rw [Graph.whole,Diagram.whole,List.length_ofFn];omega),sub_zero]
    rfl

end HaefligerThurston.Localize
