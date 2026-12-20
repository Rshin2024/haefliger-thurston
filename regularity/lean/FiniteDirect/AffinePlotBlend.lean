import FiniteDirect.AffinePlotMesh

/-!
# The straightening homotopy through genuine diffeomorphisms

The time parameter and the original simplex parameter are both affine
functions on a prism simplex. At each point the spatial derivative of
the interpolated displacement is bounded by 1/4. The open-neighborhood
lemma therefore applies, including on boundary faces.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k m n : ℕ}

def Thin (σ : Plot E n) : Prop :=
  ∀ t u, gauge (σ.val t * (σ.val u)⁻¹) 1 ≤ 1/4

lemma AtLevel.thin {σ : Plot E n} {b m : ℕ} (h : AtLevel b m 0 σ) : Thin σ :=
  fun t s => (h.all t s).2

omit [FiniteDimensional ℝ E] in
lemma Thin.value {σ : Plot E n} (h : Thin σ) (t : Point n) : gauge (σ.val t) 1 ≤ 1/4 := by
  simpa only [σ.based,inv_one,mul_one] using h t (last n)

omit [FiniteDimensional ℝ E] in
lemma Thin.vertices {σ : Plot E n} (h : Thin σ) :
    SmallVertices (fun i => σ.val (corner i)) :=
  fun _ => h.value _

omit [FiniteDimensional ℝ E] in
lemma Thin.face {σ : Plot E (n+1)} (h : Thin σ) (i : Fin (n+2)) : Thin (σ.face i) := by
  intro t u
  rw [Plot.face,Plot.pull_ratio]
  exact h _ _

abbrev Mark (n : ℕ) := Point n × ↥(Icc (0:ℝ) 1)
def low (i : Fin (n+1)) : Mark n := (corner i,⟨0,le_rfl,zero_le_one⟩)
def high (i : Fin (n+1)) : Mark n := (corner i,⟨1,zero_le_one,le_rfl⟩)

namespace Prism

def base (v : Fin (m+1) → Mark n) := fun i => (v i).1
def stamp (v : Fin (m+1) → Mark n) := mix (fun i => (v i).2.val)
def point (v : Fin (m+1) → Mark n) (t : Point m) := bary (base v) t
def time (v : Fin (m+1) → Mark n) (t : Point m) := stamp v t.val

lemma time_mem (v : Fin (m+1) → Mark n) (t : Point m) : time v t ∈ Icc (0:ℝ) 1 := by
  rw [time,stamp,mix_apply]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (positive t i) (v i).2.property.1
  · exact (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (positive t i)
      (v i).2.property.2)).trans_eq (weights t)

def value (σ : Plot E n) (p : Point n) (r : ℝ) (x : E) :=
  (1-r) • (σ.val p • x) + r • mix (fun i => σ.val (corner i) • x) p.val

def displacement (σ : Plot E n) (v : Fin (m+1) → Mark n) (t : Point m) :=
  (1-time v t) • move (σ.val (point v t)) +
    time v t • affineMove (fun i => σ.val (corner i)) (point v t)

omit [FiniteDimensional ℝ E] in
lemma expression (σ : Plot E n) (v : Fin (m+1) → Mark n) (t : Point m) (x : E) :
    x + displacement σ v t x = value σ (point v t) (time v t) x := by
  rw [displacement,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,move_apply,value,
    ← affineMove_formula (fun i => σ.val (corner i))]
  generalize σ.val (point v t) • x = y
  module

omit [FiniteDimensional ℝ E] in
lemma varies (σ : Plot E n) (v : Fin (m+1) → Mark n) : Varies (displacement σ v) := by
  have h₁ := σ.smooth.move.pull (base v)
  have h₂ := (affineMove_varies (fun i => σ.val (corner i))).pull (base v)
  have ha : ContDiff ℝ ∞ (fun x => 1 - stamp v x) :=
    contDiff_const.sub (stamp v).contDiff
  exact (h₁.smul ha).add (h₂.smul (stamp v).contDiff)

lemma derivative {σ : Plot E n} (h : Thin σ) (v : Fin (m+1) → Mark n)
    (t : Point m) (x : E) : ‖fderiv ℝ (displacement σ v t) x‖ ≤ 1/4 := by
  let u := move (σ.val (point v t))
  let a := affineMove (fun i => σ.val (corner i)) (point v t)
  have hu : DifferentiableAt ℝ u x := (smooth_move _).differentiable (by simp) _
  have ha : DifferentiableAt ℝ a x :=
    ((affineMove_varies _).smooth _).differentiable (by simp) _
  have hu' : DifferentiableAt ℝ ((1-time v t) • u) x := hu.const_smul _
  have ha' : DifferentiableAt ℝ (time v t • a) x := ha.const_smul _
  have hk := derivative_of_gauge (h.value (point v t)) x
  have hl := affineMove_bound h.vertices (point v t) x
  have hz := (time_mem v t).1
  have hp := sub_nonneg.mpr (time_mem v t).2
  rw [displacement,fderiv_add hu' ha',fderiv_const_smul hu,fderiv_const_smul ha]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg hz]
  exact (add_le_add (mul_le_mul_of_nonneg_left hk hp)
    (mul_le_mul_of_nonneg_left hl hz)).trans_eq (by ring)

def raw (σ : Plot E n) (v : Fin (m+1) → Mark n) : Point m → Diff E := by
  classical
  exact if h : Thin σ then ((varies σ v).realize (derivative h v)).choose else fun _ => 1

lemma admissible (σ : Plot E n) (v : Fin (m+1) → Mark n) : Admits (raw σ v) := by
  classical
  by_cases h : Thin σ
  · rw [raw,dite_eq_left h]
    exact ((varies σ v).realize (derivative h v)).choose_spec.1
  · rw [raw,dite_eq_right h]
    exact Admits.constant _

lemma raw_apply {σ : Plot E n} (h : Thin σ) (v : Fin (m+1) → Mark n) (t : Point m) (x : E) :
    raw σ v t • x = value σ (point v t) (time v t) x := by
  classical
  rw [raw,dite_eq_left h]
  exact (((varies σ v).realize (derivative h v)).choose_spec.2 t x).trans (expression _ _ _ _)

def sweep (σ : Plot E n) (v : Fin (m+1) → Mark n) : Plot E m :=
  Plot.normalize _ (admissible σ v)

end Prism
end FiniteOrderTools.AffinePlot
