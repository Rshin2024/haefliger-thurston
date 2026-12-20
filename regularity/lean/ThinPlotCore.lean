import ThinPlotExtension
import ThinArrayTail
import AffinePlotSimplicial

/-!
# Simultaneous smooth simplices with shrinking supports

Use the same based representatives as for one ordinary plot.
Each simultaneous simplex has a single witness, a common compact
support bound, and rapid joint displacement estimates. A finite
exceptional set is handled by the ordinary compact support of each plot.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Metric Real

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {w v : Witness a}
  {n m : ℕ} {x y : I → Plot (D × P) n}

structure PlotOver (w : Witness a) (x : I → Plot (D × P) n) : Prop where
  smooth : Varying w (fun i => (x i).val)
  supports : ∃ R : ℝ, 0 ≤ R ∧ ∀ i t, Fixes (box D P (w.val i) R) ((x i).val t)

lemma PlotOver.relax (h : PlotOver w x) (e : v.val ≤ w.val) : PlotOver v x := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨Extension.relax h.smooth e,R,hr,fun i t =>
    fixes_le (hR i t) (box_le (e i) hr le_rfl)⟩

lemma plot_fits (σ : Plot (D × P) n) (s : ℝ) (hs : 0 ≤ s) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t, Fixes (box D P s R) (σ.val t) := by
  obtain ⟨b,hb⟩ := σ.support
  refine ⟨exp s*b,by positivity,?_⟩
  intro t
  apply fixes_le (Inside.fixes (hb t))
  intro z hz
  rw [mem_closedBall_zero_iff,Prod.norm_def] at hz
  rw [box_iff,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  exact ⟨le_of_max_le_left hz,(le_of_max_le_right hz).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp_iff.mpr hs))⟩

lemma plot_from_tail (h : Varying w (fun i => (x i).val)) {R : ℝ} (hr : 0 ≤ R)
    (he : ∀ᶠ i in cofinite, ∀ t, Fixes (box D P (w.val i) R) ((x i).val t)) : PlotOver w x := by
  choose S hs hS using fun i => plot_fits (x i) (w.val i) (w.nonneg i)
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp he).image S).exists_le
  refine ⟨h,max R b,hr.trans (le_max_left ..),?_⟩
  intro i t
  by_cases e : ∀ u, Fixes (box D P (w.val i) R) ((x i).val u)
  · exact fixes_le (e t) (box_le le_rfl hr (le_max_left ..))
  · have k : S i ≤ b := hb _ ⟨i,e,rfl⟩
    exact fixes_le (hS i t) (box_le le_rfl (hs i) (k.trans (le_max_right ..)))

lemma PlotOver.eventually (h : PlotOver w x) (e : x =ᶠ[cofinite] y) : PlotOver w y := by
  obtain ⟨R,hr,hR⟩ := h.supports
  apply plot_from_tail _ hr
  · filter_upwards [e] with i hi
    rw [← hi]
    exact hR i
  · exact Extension.congr h.smooth (e.mono fun _ h => by dsimp only; rw [h])

lemma constant_value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Point n) :
    (Plot.constant (E:=E)).val t = 1 := mul_inv_cancel _

lemma PlotOver.constant (w : Witness a) :
    PlotOver w (fun _ => (Plot.constant : Plot (D × P) n)) := by
  refine ⟨?_,0,le_rfl,?_⟩
  · unfold Varying
    simp only [constant_value]
    exact Extension.constant (Decays.one _)
  · intro i t
    rw [constant_value]
    exact fun _ _ => rfl

variable [ProperSpace D] [ProperSpace P]

lemma PlotOver.slice (h : PlotOver w x) (t : I → Point n) :
    Over w (fun i => (x i).val (t i)) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨h.smooth.slice t,R,hr,fun i => hR i _⟩

lemma PlotOver.pull (h : PlotOver w x) (u : Fin (m+1) → Point n) :
    PlotOver w (fun i => (x i).pull u) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨(h.smooth.pull u).normalized (fun i => (x i).smooth.pull u),R,hr,?_⟩
  intro i t
  rw [Plot.pull_apply]
  exact (hR i _).mul (hR i _).inv

abbrev Simplex (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] (n : ℕ) :=
  {x : I → Plot (D × P) n // ∃ w : Witness a, PlotOver w x}

namespace Simplex

def base : Simplex a D P n := ⟨_,a.initial,PlotOver.constant _⟩

def pull (σ : Simplex a D P n) (u : Fin (m+1) → Point n) : Simplex a D P m :=
  ⟨fun i => (σ.val i).pull u,by
    obtain ⟨w,h⟩ := σ.property
    exact ⟨w,h.pull u⟩⟩

def face (σ : Simplex a D P (n+1)) (j : Fin (n+2)) := σ.pull (facePoints j)

def sample (σ : Simplex a D P n) (t : Point n) : arrays a D P :=
  ⟨fun i => (σ.val i).val t,by
    obtain ⟨w,h⟩ := σ.property
    exact ⟨w,h.slice (fun _ => t)⟩⟩

lemma sample_last (σ : Simplex a D P n) : σ.sample (AffinePlot.last n) = 1 :=
  Subtype.ext (funext fun i => (σ.val i).based)

lemma sample_face (σ : Simplex a D P (n+1)) (j : Fin (n+2)) (k : Fin (n+1)) :
    (σ.face j).sample (corner k) = σ.sample (corner (j.succAbove k)) *
      (σ.sample (corner (j.succAbove (Fin.last n))))⁻¹ :=
  Subtype.ext (funext fun i => (σ.val i).face_vertex j k)

end Simplex
end HaefligerThurston.ThinArray
