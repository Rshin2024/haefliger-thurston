import PrefixTransportFull
import EvaluationODE
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
/-!
# Smooth time-one negative flow for periodic vector fields

Global existence comes from bounded velocity and global Lipschitz
control. Joint regularity follows by cutting the field off on a large
ball around each initial point and using uniqueness of trajectories.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Evaluation Phase Metric Set Filter
open scoped Topology ContDiff NNReal
variable {ι : Type} [Fintype ι] {F : Space ι → Space ι}

abbrev Field (ι : Type) [Fintype ι] := Space ι → Space ι

structure Regular (F : Field ι) : Prop where
  smooth : ContDiff ℝ ∞ F
  per : Periodic (standard ι) F

namespace Regular
lemma negative (h : Regular F) : Regular (-F) :=
  ⟨h.smooth.neg,fun v x => congrArg Neg.neg (h.per v x)⟩

lemma zero (ι : Type) [Fintype ι] : Regular (0:Field ι) := ⟨contDiff_const,fun _ _ => rfl⟩

lemma lip (h : Regular F) : ∃ K : ℝ≥0, LipschitzWith K F := by
  obtain ⟨C,hC⟩ := (h.per.fd h.smooth).bound (h.smooth.continuous_fderiv (by simp))
  refine ⟨C.toNNReal,lipschitzWith_of_nnnorm_fderiv_le (h.smooth.differentiable (by simp)) ?_⟩
  exact fun x => show ‖fderiv ℝ F x‖ ≤ (C.toNNReal:ℝ) from (hC x).trans (Real.le_coe_toNNReal _)

lemma system (h : Regular F) : Nonempty (Global.System F) := by
  obtain ⟨C,hC⟩ := h.per.bound h.smooth.continuous
  obtain ⟨K,hK⟩ := h.lip
  exact Global.system hK (L:=C.toNNReal) fun x => (hC x).trans (Real.le_coe_toNNReal _)

lemma reach (G : Global.System F) {C : ℝ} (h : ∀ y, ‖F y‖ ≤ C) (y : Space ι)
    (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : ‖G.map t y - y‖ ≤ C := by
  have h₀ : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have e := (convex_Ioo (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (G.velocity u y).hasDerivWithinAt) (fun _ _ => h _) h₀ ht
  rw [G.initial,Real.norm_eq_abs,sub_zero] at e
  exact e.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (h y)) (abs_lt.mpr ht).le)

lemma truncated (h : Regular F) (x : Space ι) {C : ℝ} (hc : 0 ≤ C) :
    ∃ u : Field ι, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ∀ y ∈ closedBall x (C+2), u y = F y := by
  let φ : ContDiffBump x := ⟨C+2,C+3,by linarith,by linarith⟩
  refine ⟨fun y => φ y • F y,φ.contDiff.smul h.smooth,?_,?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall x φ.rOut)
    intro y hy
    rw [φ.zero_of_le_dist (lt_of_not_ge (mt mem_closedBall.mpr hy)).le,zero_smul]
  · intro y hy
    dsimp only;rw [φ.one_of_mem_closedBall hy,one_smul]

lemma compare {u : Field ι} {A : ℝ≥0} {x : Space ι} {C : ℝ}
    (hC : ∀ y, ‖F y‖ ≤ C) (hA : LipschitzWith A u)
    (h : ∀ y ∈ closedBall x (C+2), u y = F y) (G : Global.System F) (H : Global.System u)
    {s : ℝ} {y : Space ι} (hs : s ∈ Ioo (-1:ℝ) 1) (hy : y ∈ ball x 1) :
    G.map s y = H.map s y := by
  have he (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : u (G.map t y) = F (G.map t y) := by
    apply h
    rw [mem_closedBall,dist_eq_norm]
    rw [mem_ball,dist_eq_norm] at hy
    exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
      (add_le_add (reach G hC y t ht) (by linarith))
  have hd (t) (ht : t ∈ Ioo (-1:ℝ) 1) : HasDerivAt (fun a => G.map a y) (u (G.map t y)) t := by
    rw [he t ht];exact G.velocity _ _
  exact ODE_solution_unique_of_mem_Ioo (v:=fun _ => u) (s:=fun _ => univ)
    (fun _ _ => hA.lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num)
    (f:=fun t => G.map t y) (g:=fun t => H.map t y)
    (fun t ht => ⟨hd t ht,trivial⟩)
    (fun t _ => ⟨H.velocity _ _,trivial⟩) ((G.initial _).trans (H.initial _).symm) hs

lemma smooth_system (h : Regular F) (G : Global.System F) :
    ContDiff ℝ ∞ (Function.uncurry G.map) := by
  obtain ⟨C,hC⟩ := h.per.bound h.smooth.continuous
  have hc := (norm_nonneg _).trans (hC 0)
  obtain ⟨K,hK⟩ := h.lip
  apply G.smooth hK
  intro x
  obtain ⟨u,hu,hk,he⟩ := h.truncated x hc
  obtain ⟨H,hH⟩ := smooth_global hu hk
  obtain ⟨A,hA⟩ := Evaluation.Path.lipschitz hu hk
  apply hH.contDiffAt.congr_of_eventuallyEq
  have ht : ∀ᶠ p : ℝ × Space ι in 𝓝 (0,x), p.1 ∈ Ioo (-1:ℝ) 1 :=
    continuousAt_fst.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hv : ∀ᶠ p : ℝ × Space ι in 𝓝 (0,x), p.2 ∈ ball x 1 :=
    continuousAt_snd.eventually (ball_mem_nhds _ zero_lt_one)
  filter_upwards [ht,hv] with p hp hy
  exact compare hC hA he G H hp hy

end Regular

/- The total extension away from smooth periodic fields is unused. -/
open Classical in
def wind (F : Field ι) : ℝ → Field ι :=
  if h : Regular F then (Classical.choice h.negative.system).map else fun _ => id

def omega (F : Field ι) := wind F 1

namespace Regular

lemma flow (h : Regular F) : ∃ G : Global.System (-F), wind F = G.map :=
  ⟨Classical.choice h.negative.system,by rw [wind,dite_eq_left h]⟩

lemma initial (h : Regular F) (x : Space ι) : wind F 0 x = x := by
  obtain ⟨G,e⟩ := h.flow;rw [e,G.initial]

lemma velocity (h : Regular F) (s : ℝ) (x : Space ι) :
    HasDerivAt (fun t => wind F t x) (-F (wind F s x)) s := by
  obtain ⟨G,e⟩ := h.flow;rw [e];exact G.velocity _ _

lemma joint (h : Regular F) : ContDiff ℝ ∞ (Function.uncurry (wind F)) := by
  obtain ⟨G,e⟩ := h.flow;rw [e];exact h.negative.smooth_system G

lemma atTime (h : Regular F) (s : ℝ) : ContDiff ℝ ∞ (wind F s) :=
  h.joint.comp (contDiff_const.prodMk contDiff_id)

lemma law (h : Regular F) (s t : ℝ) (x : Space ι) :
    wind F t (wind F s x) = wind F (t+s) x := by
  obtain ⟨G,e⟩ := h.flow
  obtain ⟨K,hK⟩ := h.negative.lip
  rw [e,←G.add hK]

def homeo (h : Regular F) (s : ℝ) : Space ι ≃ₜ Space ι where
  toFun := wind F s
  invFun := wind F (-s)
  left_inv x := by rw [h.law,neg_add_cancel,h.initial]
  right_inv x := by rw [h.law,add_neg_cancel,h.initial]
  continuous_toFun := (h.atTime s).continuous
  continuous_invFun := (h.atTime (-s)).continuous

lemma shift (h : Regular F) (v : Space ι) (hv : ∀ y, F (v+y) = F y) (s : ℝ) (x : Space ι) :
    wind F s (v+x) = v + wind F s x := by
  obtain ⟨K,hK⟩ := h.negative.lip
  have he := ODE_solution_unique_univ (v:=fun _ => -F) (s:=fun _ => univ)
    (t₀:=0) (f:=fun t => wind F t (v+x)) (g:=fun t => v + wind F t x)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨h.velocity t _,trivial⟩)
    (fun t => ⟨by rw [Pi.neg_apply,hv]; exact (h.velocity t x).const_add v,trivial⟩)
    (by rw [h.initial,h.initial])
  exact congrFun he s

lemma omega_per (h : Regular F) : Periodic (standard ι) (omega F-id) := by
  intro v x
  rw [Pi.sub_apply,Pi.sub_apply,omega,h.shift _ (h.per v),id_eq,id_eq,add_sub_add_left_eq_sub]

end Regular

lemma omega_zero (ι : Type) [Fintype ι] : omega (0:Field ι) = id := by
  have h := Regular.zero ι
  obtain ⟨K,hK⟩ := h.negative.lip
  funext x
  have e := ODE_solution_unique_univ (v:=fun _ => -(0:Field ι)) (s:=fun _ => univ)
    (t₀:=0) (f:=fun t => wind 0 t x) (g:=fun _ => x)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨h.velocity t _,trivial⟩)
    (fun t => ⟨by simpa using (hasDerivAt_const t x),trivial⟩) (h.initial _)
  exact congrFun e 1

end HaefligerThurston.Prefix.Torus
