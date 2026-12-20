import ThinCompareContraction

/-!
# From a stronger strip to a family narrow in every coordinate

These are chain maps on projected families. The all-thin model uses
the zero space as its passive factor.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Comparison
open Rapid Filter Real Set Metric AffinePlot Placement.Linear
open Assembly.Rates (Dominates)

variable {I E F D P X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a b : Weight I} {n : ℕ}

abbrev Trivial := Fin 0 → ℝ

def remove (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × Trivial) ≃L[ℝ] E := ContinuousLinearEquiv.prodUnique ℝ E Trivial

def coordinates (g : I → Model.Map (ordinary E) (ordinary F)) :
    Values I E →+ Values I F where
  toFun z i := (g i).linear (z i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma coordinate_values (g : I → Model.Map (ordinary E) (ordinary F)) (x : I → Plot E n) :
    coordinates g (values x) = values (fun i => (g i).f (x i)) :=
  funext (fun _ => Model.Map.linear_red _ _)

def projectMap (g : I → Model.Map (ordinary (D × P)) (ordinary (X × Y)))
    (he : ∀ n, ∀ x : Simplex a D P n, ∃ w : Witness b,
      PlotOver w (fun i => (g i).f (x.val i))) :
    Assembly.ChainMap (slots a D P).Q (slots b X Y).Q where
  f := coordinates g
  grade n _ hz := by
    apply on_values hz
    intro x
    rw [coordinate_values]
    obtain ⟨w,hw⟩ := he n x
    exact admissible hw
  commute _ z _ := funext fun i => (g i).commute (z i)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma forget_over {w : Witness a} {x : I → Plot ((D × P) × Trivial) n}
    (h : PlotOver w x) : PlotOver w (fun i => changed (remove (D × P)) (x i)) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨Placement.Plan.varying_linear _ h.smooth,R,hr,?_⟩
  intro i t
  apply fixes_linear _ (hR i t)
  intro z hz
  have he := (box_iff.mp hz).1
  rw [Prod.norm_def] at he
  exact box_iff.mpr ⟨le_of_max_le_left he,(le_of_max_le_right he).trans
    (mul_le_of_le_one_left hr (exp_le_one_iff.mpr (neg_nonpos.mpr (w.nonneg i))))⟩

def forget (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.ChainMap (slots a (D × P) Trivial).Q (slots a D P).Q :=
  projectMap (fun _ => linearMap (remove (D × P))) (fun _ x => by
    obtain ⟨w,hw⟩ := x.property
    exact ⟨w,forget_over hw⟩)

def pad (b : Weight I) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (i : I) :
    Model.Map (ordinary (ℝ × P)) (ordinary ((ℝ × P) × Trivial)) :=
  (linearMap (remove (ℝ × P)).symm).comp ((Length.full b).frame P i).ordinaryMap

lemma into_over (e : Dominates b.val a.val) (x : Simplex b ℝ P n) :
    ∃ v : Witness a, PlotOver v (fun i => (pad b P i).f (x.val i)) := by
  let h := Length.full b
  let v : Witness a := ⟨b.val,fun i => (b.positive i).le,e⟩
  obtain ⟨w,hw⟩ := h.preserves x
  obtain ⟨R,hr,hR⟩ := h.support x
  refine ⟨v,Placement.Plan.varying_linear (remove (ℝ × P)).symm
    (varying_at (v:=v) hw.smooth w.faster.eventually_le),R,hr,?_⟩
  intro i t
  apply fixes_linear (remove (ℝ × P)).symm (hR i t)
  intro z hz
  apply box_iff.mpr
  refine ⟨mem_closedBall_zero_iff.mp hz,?_⟩
  change ‖(default:Trivial)‖ ≤ R
  rw [Subsingleton.elim (default:Trivial) 0,norm_zero]
  exact hr

def into (e : Dominates b.val a.val) (P : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.ChainMap (slots b ℝ P).Q (slots a (ℝ × P) Trivial).Q :=
  projectMap (pad b P) (fun _ x => into_over e x)

lemma forget_into (e : Dominates b.val a.val) (z : Values I (ℝ × P)) :
    (forget a ℝ P).f ((into e P).f z) =
      fun i => ((Length.full b).frame P i).ordinaryMap.linear (z i) := by
  funext i
  change (linearMap (remove (ℝ × P))).linear ((pad b P i).linear (z i)) = _
  rw [pad,Model.Map.comp_linear]
  exact linear_restore (remove (ℝ × P)).symm _

end HaefligerThurston.ThinArray.Internal.Comparison
