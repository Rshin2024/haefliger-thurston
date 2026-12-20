import ThinScaleDirection

/-!
# Actual rank-one scaling, its support estimate and its path
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Real Set Filter
open scoped ContDiff

variable {I D P E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : Weight I} {d : I → ℝ}

lemma Spatial.ext {f g : Spatial E} (e : f.perm = g.perm) : f = g := by
  cases f;cases g;cases e;rfl

namespace Direction

variable (V : Direction a D) (h : Positive a d)

def scale (h : Positive a d) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  V.chart P (fun i => Line.dilation (d i) (h.pos i))

lemma scale_apply (i : I) (z : D × P) : (V.scale h P i).perm z =
    z + ((d i-1) * V.level i z.1) • (V.vector,0) := by
  rw [sub_mul,one_mul]
  rfl

lemma scale_level (i : I) (z : D × P) :
    ‖((V.scale h P i).perm z).1‖ ≤
      ((d i+1) * ‖V.level i‖ + 1) * ‖z.1‖ := by
  rw [V.scale_apply,Prod.fst_add,Prod.smul_fst]
  apply (norm_add_le _ _).trans
  rw [norm_smul,V.unit,mul_one,norm_mul,add_mul _ (1:ℝ),one_mul,add_comm ‖z.1‖,
    mul_assoc]
  have he : ‖d i - 1‖ ≤ d i+1 := by
    simpa only [Real.norm_of_nonneg (h.pos i).le,norm_one] using norm_sub_le (d i) 1
  exact add_le_add (mul_le_mul he ((V.level i).le_opNorm _) (norm_nonneg _)
    (add_nonneg (h.pos i).le zero_le_one)) le_rfl

lemma scale_adapt (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e : ∀ᶠ i in cofinite, a.val i ≤ b.val i) (w : Witness b) :
    Adapts w (V.scale h P) := by
  let v := WitnessHalf w
  have hk := ((h.direct.add_one (fun i => (a.positive i).le)).mul V.bound).add_one
    (fun i => (a.positive i).le)
  have he := moderate_exp (moderate_raise hk (fun i => (b.positive i).le) e)
    b.proper v.faster
  refine ⟨v,fun i => half_le_self (w.nonneg i),?_⟩
  intro R hr
  refine ⟨R,hr,?_⟩
  filter_upwards [he] with i hi
  intro z hz
  obtain ⟨hx,hy⟩ := box_iff.mp hz
  rw [box_iff]
  refine ⟨(V.scale_level h i z).trans ?_,?_⟩
  · apply (mul_le_mul hi hx (norm_nonneg _) (exp_pos _).le).trans
    rw [← mul_assoc,← exp_add,show v.val i + -w.val i = -v.val i by
      change w.val i / 2 + -w.val i = -(w.val i/2)
      ring]
  · rw [scale,chart_apply,move_second]
    exact hy

lemma scale_motion (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e : ∀ᶠ i in cofinite, a.val i ≤ b.val i) :
    Motion b (V.scale h P) where
  cost := V.cost P (fun i => (b.positive i).le) e
    ((Line.regular_dilation h).raise (fun i => (b.positive i).le) e)
  adapt := V.scale_adapt h P e

lemma motion (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Motion a (V.scale h P) :=
  V.scale_motion h P (Eventually.of_forall (fun _ => le_rfl))

lemma reachable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (i : I) :
    Reachable (V.scale h P i) := by
  let F (t : ℝ) (j : I) := Line.dilation (exp (t * log (d j))) (exp_pos _)
  refine ⟨fun t => V.chart P (F t) i,?_,?_,?_⟩
  · have hh : ContDiff ℝ ∞ (fun q : ℝ × D × P => V.level i q.2.1) :=
      (V.level i).contDiff.comp contDiff_snd.fst
    exact contDiff_snd.add
      (((((contDiff_fst.mul contDiff_const).exp).mul hh).sub hh).smul contDiff_const)
  · apply Equiv.ext
    intro z
    change z + (exp (0 * log (d i)) * V.level i z.1 - V.level i z.1) • (V.vector,0) = z
    simp
  · apply Spatial.ext
    apply Equiv.ext
    intro z
    change z + (exp (1 * log (d i)) * V.level i z.1 - V.level i z.1) • (V.vector,0) =
      z + (d i * V.level i z.1 - V.level i z.1) • (V.vector,0)
    rw [one_mul,exp_log (h.pos i)]

end Direction
end HaefligerThurston.ThinArray.Internal
