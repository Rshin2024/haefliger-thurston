import EvaluationExistence
/-!
# Global trajectories and propagation of joint regularity

For a bounded globally Lipschitz autonomous field, local Picard-Lindelöf
solutions on arbitrary time windows glue by uniqueness. It suffices to
establish joint smoothness at time zero: at each finite order the good
times along a trajectory form a nonempty clopen subset of ℝ.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Global
open Set Metric Filter
open scoped Topology ContDiff NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {K L : ℝ≥0}

structure System (F : E → E) where
  map : ℝ → E → E
  initial : ∀ x, map 0 x = x
  velocity : ∀ (s : ℝ) x, HasDerivAt (fun t => map t x) (F (map s x)) s

section trajectories
variable [CompleteSpace E] (hk : LipschitzWith K F) (hl : ∀ x, ‖F x‖ ≤ L)
include hk hl

lemma window (x : E) (r : ℝ) (hr : 0 < r) :
    ∃ g : ℝ → E, g 0 = x ∧ ∀ t ∈ Ioo (-r) r, HasDerivAt g (F (g t)) t := by
  let t₀ : Icc (-r) r := ⟨0,neg_nonpos.mpr hr.le,hr.le⟩
  let a : ℝ≥0 := ⟨L*r,mul_nonneg L.coe_nonneg hr.le⟩
  have h : IsPicardLindelof (fun _ => F) t₀ x a 0 L K := by
    refine ⟨fun _ _ => hk.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ x _ => hl x,?_⟩
    change L * max (r-0) (0-(-r)) ≤ (L:ℝ)*r - ((0:ℝ≥0):ℝ)
    simp
  obtain ⟨g,hg,hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨g,hg,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

lemma whole (x : E) :
    ∃ g : ℝ → E, g 0 = x ∧ ∀ t, HasDerivAt g (F (g t)) t := by
  choose a ha hd using fun t : ℝ => window hk hl x (|t|+1) (by positivity)
  let g := fun t => a t t
  have same (u t : ℝ) (ht : |t| < |u|+1) : g t = a u t := by
    let r := min (|t|+1) (|u|+1)
    have hr : 0 < r := by unfold r;positivity
    have h₀ : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
    have h₁ : Ioo (-r) r ⊆ Ioo (-(|t|+1)) (|t|+1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left ..)) (min_le_left ..)
    have h₂ : Ioo (-r) r ⊆ Ioo (-(|u|+1)) (|u|+1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right ..)) (min_le_right ..)
    exact ODE_solution_unique_of_mem_Ioo (v:=fun _ => F) (s:=fun _ => univ)
      (fun _ _ => hk.lipschitzOnWith) h₀
      (fun v hv => ⟨hd t v (h₁ hv),trivial⟩) (fun v hv => ⟨hd u v (h₂ hv),trivial⟩)
      ((ha t).trans (ha u).symm) (show t ∈ Ioo (-r) r from
        abs_lt.mp (lt_min (by linarith) ht))
  refine ⟨g,ha 0,fun u => ?_⟩
  have hu : u ∈ Ioo (-(|u|+1)) (|u|+1) := abs_lt.mp (by linarith)
  apply (hd u u hu).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
  exact same u t (abs_lt.mpr ht)

theorem system : Nonempty (System F) := by
  choose a ha hd using whole hk hl
  exact ⟨fun t x => a x t, ha, fun s x => hd x s⟩

end trajectories

namespace System
variable (G : System F)

lemma add (hk : LipschitzWith K F) (s t : ℝ) (x : E) :
    G.map (t+s) x = G.map t (G.map s x) := by
  have e := ODE_solution_unique_univ (v:=fun _ => F) (s:=fun _ => univ)
    (t₀:=0) (f:=fun r => G.map (r+s) x) (g:=fun r => G.map r (G.map s x))
    (fun _ => hk.lipschitzOnWith) (fun r => ⟨(G.velocity (r+s) x).comp_add_const r s,trivial⟩)
    (fun r => ⟨G.velocity _ _,trivial⟩) (by rw [zero_add,G.initial])
  exact congrFun e t

lemma promote (hk : LipschitzWith K F) (r : ℕ) {s t : ℝ} {x : E}
    (hs : ContDiffAt ℝ r (Function.uncurry G.map) (s,x))
    (ht : ContDiffAt ℝ r (Function.uncurry G.map) (t-s,G.map s x)) :
    ContDiffAt ℝ r (Function.uncurry G.map) (t,x) := by
  have h₁ : ContDiffAt ℝ r (fun p : ℝ × E => G.map s p.2) (t,x) :=
    hs.comp (f:=fun p : ℝ × E => (s,p.2)) (t,x) (contDiffAt_const.prodMk contDiffAt_snd)
  have h₂ : ContDiffAt ℝ r (fun p : ℝ × E => (p.1-s,G.map s p.2)) (t,x) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk h₁
  apply (ht.comp (f:=fun p : ℝ × E => (p.1-s,G.map s p.2)) (t,x) h₂).congr_of_eventuallyEq
  exact Eventually.of_forall (fun p => by
    change G.map p.1 p.2 = G.map (p.1-s) (G.map s p.2)
    rw [←G.add hk,sub_add_cancel])

theorem smooth (hk : LipschitzWith K F)
    (h₀ : ∀ x, ContDiffAt ℝ ∞ (Function.uncurry G.map) (0,x)) :
    ContDiff ℝ ∞ (Function.uncurry G.map) := by
  rw [contDiff_infty]
  intro r
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,x⟩
  let P := {s | ContDiffAt ℝ r (Function.uncurry G.map) (s,x)}
  have h (y : E) : ContDiffAt ℝ r (Function.uncurry G.map) (0,y) := (h₀ y).of_le (by simp)
  have ho : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hs' : ContDiffAt ℝ r (Function.uncurry G.map) (s,x) := hs
    have e : ContinuousAt (fun u : ℝ => (u,x)) s := continuousAt_id.prodMk continuousAt_const
    exact e.tendsto.eventually (hs'.eventually (by simp))
  have hc : IsClosed P := by
    apply isClosed_of_closure_subset
    intro u hu
    have ht : Tendsto (fun v => (u-v,G.map v x)) (𝓝 u) (𝓝 (0,G.map u x)) := by
      simpa using ((continuousAt_const.sub continuousAt_id).prodMk
        (G.velocity u x).continuousAt).tendsto (f:=fun v => (u-v,G.map v x))
    obtain ⟨s,hs,he⟩ := ((mem_closure_iff_frequently.mp hu).and_eventually
      (ht.eventually ((h (G.map u x)).eventually (by simp)))).exists
    exact G.promote hk r hs he
  have eq : P = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,h x⟩
  exact (show t ∈ P from eq.symm ▸ mem_univ t)

end System
end HaefligerThurston.Evaluation.Global
