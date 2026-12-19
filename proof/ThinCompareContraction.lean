import ThinCompareExp
import ThinScaleStrip

/-!
# Single-step contraction at a stronger weight

Under weight b, multiplication of every spatial coordinate by exp(-b)
is an allowed transformation. It is a passive path followed by an
ordinary positive change of the first coordinate.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Comparison
open Rapid Real Set Filter Metric AffinePlot Placement.Linear

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {r : I → ℝ} {n p : ℕ}

structure Length (a : Weight I) (r : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ r i
  le : r ≤ a.val

namespace Length

variable (h : Length a r)

lemma full (a : Weight I) : Length a a.val := ⟨fun i => (a.positive i).le,le_rfl⟩

def shrink (r : I → ℝ) (i : I) := exp (-r i)

lemma positive (h : Length a r) : Positive a (shrink r) := by
  refine ⟨fun _ => exp_pos _,moderate_smaller (Moderate.one _)
    (fun _ => (exp_pos _).le) (fun i => exp_le_one_iff.mpr (neg_nonpos.mpr (h.nn i))),
    moderate_smaller (exp_cost a) (fun i => (inv_pos.mpr (exp_pos _)).le) ?_⟩
  intro i
  change (exp (-r i))⁻¹ ≤ exp (a.val i)
  rw [← exp_neg,neg_neg]
  exact exp_le_exp.mpr (h.le i)

def path (r : I → ℝ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (i : I) (t : ℝ) :
    Equiv.Perm P where
  toFun z := exp (-r i * t) • z
  invFun z := exp (r i * t) • z
  left_inv z := by
    dsimp only
    rw [smul_smul,← exp_add,neg_mul,add_neg_cancel,exp_zero,one_smul]
  right_inv z := by
    dsimp only
    rw [smul_smul,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_smul]

lemma passive (h : Length a r) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Passive a (path r P) where
  start i := by apply Equiv.ext;intro z;simp [path]
  image R hr := by
    refine ⟨R,hr,?_⟩
    intro i t ht y hy
    change ‖exp (-r i * t) • y‖ ≤ R
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.nn i)) ht.1))).trans hy
  forward R hr := path_jets P (r:=fun i => -r i) (fun i => by
    rw [abs_neg,abs_of_nonneg (h.nn i)];exact h.le i) hr
  inverse R hr := path_jets P (r:=r) (fun i => by rw [abs_of_nonneg (h.nn i)];exact h.le i) hr

def frame (h : Length a r) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (i : I) :
    Spatial (ℝ × P) :=
  ((h.passive P).endpoint ℝ i).after ((realDirection a).scale h.positive P i)

lemma frame_apply (i : I) (x : ℝ × P) : (h.frame P i).perm x = exp (-r i) • x := by
  change ((h.passive P).endpoint ℝ i).perm (((realDirection a).scale h.positive P i).perm x) = _
  rw [real_scale]
  change (exp (-r i) * x.1,exp (-r i * 1) • x.2) = _
  rw [mul_one]
  rfl

variable [FiniteDimensional ℝ P]

theorem stable (h : Length a r) (P : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (low : ∀ b : Weight I, Lower b ℝ P (p+1)) : Stable a (p+1) (h.frame P) :=
  (((h.passive P).motion ℝ).stable ((h.passive P).smooth_invariance low)).after
    ((realDirection a).stable h.positive P low)

lemma preserves (x : Simplex a ℝ P n) :
    ∃ w : Witness a, PlotOver w (fun i => (h.frame P i).plot (x.val i)) := by
  let f := ((h.passive P).motion ℝ).simplices
  let g := ((realDirection a).motion h.positive P).simplices
  have e : (fun i => (h.frame P i).plot (x.val i)) = (f.f (g.f x)).val := by
    funext i
    apply Plot.ext
    intro t
    exact Subtype.ext (Equiv.ext fun _ => rfl)
  rw [e]
  exact (f.f (g.f x)).property

lemma support (x : Simplex a ℝ P n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i t,
      Fixes (closedBall 0 (exp (-r i)*R)) (((h.frame P i).plot (x.val i)).val t) := by
  obtain ⟨w,hw⟩ := x.property
  obtain ⟨R,hr,hR⟩ := hw.supports
  refine ⟨R,hr,?_⟩
  intro i t
  apply (h.frame P i).fixes (hR i t)
  intro z hz
  rw [mem_closedBall_zero_iff,frame_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (box_ball (w.nonneg i) hr hz))
    (exp_pos _).le

end Length
end HaefligerThurston.ThinArray.Internal.Comparison
