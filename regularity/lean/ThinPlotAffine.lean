import ThinPlotSet
import AffinePlotNaturality

/-!
# Straightening preserves thin-array estimates

All parameter points of a given late simplex lie in a common small
chart. The affine interpolant and the prism interpolation are rapid
jointly in the simplex and spatial variables. A finite collection
of exceptional slots is left unrestricted.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot AffinePlot.Prism
open scoped ContDiff

variable {I E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {w : Witness a} {m n : ℕ}
  {x : I → Plot (D × P) n}

lemma affine_extension {v : I → Fin (n+1) → Diff E}
    (h : ∀ j, Decays w.val (fun i => v i j)) :
    Extension w (fun i => affineMove (v i)) := by
  let term := fun (j : Fin (n+1)) (i : I) (t : Point n) => t.val j • move (v i j)
  have he (j : Fin (n+1)) : Extension w (term j) :=
    (Extension.constant (n:=n) (h j)).smul (contDiff_apply ℝ ℝ j)
  exact Extension.sum Finset.univ term (fun j _ => he j)

lemma PlotOver.thin [ProperSpace D] [ProperSpace P] (h : PlotOver w x) :
    ∀ᶠ i in cofinite, Thin (x i) := by
  let bad (i : I) := ¬Thin (x i)
  let : Nonempty (Point n) := ⟨corner 0⟩
  have witness (i) (hi : bad i) :
      ∃ t s, ¬gauge ((x i).val t * ((x i).val s)⁻¹) 1 ≤ 1/4 := by
    unfold bad Thin at hi
    exact not_forall.mp hi |>.imp fun _ e => not_forall.mp e
  choose! t s hs using witness
  have hk := (h.slice t).decay.mul (h.slice s).decay.inv w.nonneg
  filter_upwards [rate_little w.diverge (gauge_sub.mp hk.1 1)
    (by norm_num : (0:ℝ)<1/4)] with i hi
  exact Classical.byContradiction fun e => hs i e hi

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma varying_affine {v : I → Fin (n+1) → Diff (D × P)}
    (h : ∀ j, Decays w.val (fun i => v i j)) (he : ∀ᶠ i in cofinite,
      SmallVertices (v i) ∧ v i (Fin.last n) = 1) :
    Varying w (fun i => (affine (v i)).val) := by
  apply Extension.congr (affine_extension h)
  filter_upwards [he] with i hi
  funext t z
  rw [move_apply,affine_action hi.1 hi.2,← affineMove_formula,add_sub_cancel_left]

lemma plot_affine {v : I → Fin (n+1) → Diff (D × P)}
    (h : ∀ j, Over w (fun i => v i j)) (hb : ∀ᶠ i in cofinite, v i (Fin.last n) = 1) :
    PlotOver w (fun i => affine (v i)) := by
  have he : ∀ᶠ i in cofinite, SmallVertices (v i) ∧ v i (Fin.last n) = 1 := by
    refine Eventually.and ?_ hb
    exact eventually_all.mpr fun j => rate_little w.diverge
      (gauge_sub.mp (h j).decay.1 1) (by norm_num)
  choose R hr hR using fun j => (h j).supports
  obtain ⟨K,hK⟩ := Finite.exists_le R
  refine plot_from_tail (varying_affine (fun j => (h j).decay.1) he)
    ((hr 0).trans (hK 0)) ?_
  filter_upwards [he] with i hi
  intro t z hz
  have eq (j : Fin (n+1)) : v i j • z = z :=
    hR j i z (fun h => hz (box_le le_rfl (hr _) (hK _) h))
  change (affine (v i)).val t • z = z
  rw [affine_action hi.1 hi.2]
  simp only [eq,mix_const]

lemma varying_raw (h : PlotOver w x) (v : Fin (m+1) → Mark n) :
    Varying w (fun i => Prism.raw (x i) v) := by
  have he := affine_extension (v:=fun i j => (x i).val (corner j))
    (w:=w) (fun j => (h.slice (fun _ => corner j)).decay.1)
  have hu := Extension.pull h.smooth (base v)
  have h₀ : ContDiff ℝ ∞ (fun a => 1 - stamp v a) := contDiff_const.sub (stamp v).contDiff
  have hd : Extension w (fun i => displacement (x i) v) :=
    (hu.smul h₀).add ((he.pull (base v)).smul (stamp v).contDiff)
  apply hd.congr
  filter_upwards [h.thin] with i hi
  funext t z
  rw [move_apply,raw_apply hi,← expression,add_sub_cancel_left]

lemma PlotOver.sweep (h : PlotOver w x) (v : Fin (m+1) → Mark n) :
    PlotOver w (fun i => Prism.sweep (x i) v) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  refine plot_from_tail ((varying_raw h v).normalized (fun i => admissible (x i) v)) hr ?_
  filter_upwards [h.thin] with i hi
  have he (t : Point m) : Fixes (box D P (w.val i) R) (Prism.raw (x i) v t) := by
    intro z hz
    have e (u : Point n) : (x i).val u • z = z := hR i u z hz
    change Prism.raw (x i) v t • z = z
    rw [raw_apply hi,value]
    simp only [e,mix_const,← add_smul,sub_add_cancel,one_smul]
  exact fun t => (he t).mul (he _).inv

def Simplex.sweep (σ : Simplex a D P n) (v : Fin (m+1) → Mark n) : Simplex a D P m :=
  ⟨fun i => Prism.sweep (σ.val i) v,by
    obtain ⟨w,h⟩ := σ.property
    exact ⟨w,h.sweep v⟩⟩

end HaefligerThurston.ThinArray
