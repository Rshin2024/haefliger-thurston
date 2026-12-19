import PathsThinTail
import PlaceInitialMaps

/-! A fixed linear change on each of the two coordinate blocks
preserves every quantitative family and the whole chain structure.
The same statement works in dimension zero on either factor. -/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (e : D ≃L[ℝ] E) (f : P ≃L[ℝ] F)
open Rapid Real

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] in
lemma constant_cost (x : ℝ) (h : 0≤x) (w : Witness a) :
    Moderate w.val (fun _ => x) :=
  ⟨fun _ => h,x,0,h,le_rfl,fun _ => by simp⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] in
lemma blocks_over {x : I → Plot (D × P) n} {w : Witness a} (h : PlotOver w x) :
    PlotOver w (fun i => changed (e.prodCongr f) (x i)) := by
  obtain ⟨R,hR,t⟩ := h.supports
  let C := max ‖e.toContinuousLinearMap‖ ‖f.toContinuousLinearMap‖
  have hc : 0≤C := le_trans (norm_nonneg _) (le_max_left _ _)
  refine ⟨Initial.varying_change (fun _ => e.prodCongr f) h.smooth
    (constant_cost _ (norm_nonneg _) w) (constant_cost _ (norm_nonneg _) w)
    (Eventually.of_forall (fun _ => le_rfl)),C*R,mul_nonneg hc hR,?_⟩
  intro i q
  apply fixes_linear _ (t i q)
  intro z hz
  obtain ⟨u,v⟩ := box_iff.mp hz
  apply box_iff.mpr
  constructor
  · change ‖e z.1‖ ≤ _
    rw [mul_left_comm]
    exact (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (le_max_left _ _) u (norm_nonneg _) hc)
  exact (f.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul (le_max_right _ _) v (norm_nonneg _) hc)

def blocks (a : Weight I) (e : D ≃L[ℝ] E) (f : P ≃L[ℝ] F) :
    Model.Map (family a D P) (family a E F) :=
  Initial.linearFamily (fun _ => e.prodCongr f) (fun _ x => by
    obtain ⟨w,h⟩ := x.property
    exact ⟨_,blocks_over e f h⟩)

lemma blocks_retract (z : (family a D P).A) :
    (blocks a e.symm f.symm).linear ((blocks a e f).linear z)=z := by
  apply on_gen (f:=(blocks a e.symm f.symm).linear.comp (blocks a e f).linear)
    (g:=AddMonoidHom.id _)
  intro n x
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,AddMonoidHom.id_apply]
  apply congrArg Model.gen
  apply Simplex.ext
  intro i
  exact Plot.ext (fun t => Rapid.linear_cancel (e.prodCongr f) ((x.val i).val t))

lemma blocks_left (x : (family a D P).complex.H n) :
    (blocks a e.symm f.symm).chain.map n ((blocks a e f).chain.map n x) = x := by
  obtain ⟨z,rfl⟩ := (family a D P).complex.cls_surj n x
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((family a D P).complex.cls n) (Subtype.ext (blocks_retract e f z.val))

include e f

theorem transfer (h : Subsingleton ((family a E F).complex.H n)) :
    Subsingleton ((family a D P).complex.H n) :=
  Function.Injective.subsingleton
    (Function.LeftInverse.injective (g:=(blocks a e.symm f.symm).chain.map n)
      (f:=(blocks a e f).chain.map n) (blocks_left e f))

theorem lower_transfer (h : Lower a E F n) : Lower a D P n := by
  rintro (_|k) d y
  · exact False.elim (Nat.lt_irrefl _ d)
  exact (family_iff a D P k).mpr (transfer e f ((family_iff a E F k).mp (h _ d y)))

end HaefligerThurston.Paths.Array
