import FactorRealContinuity

/-!
# Dependence of the correction on a varying residual

Uniform Lipschitz bounds for the cumulative diffeomorphisms and their
inverses turn pointwise continuity at fixed points into continuity at
moving points. The affine formula then gives the same property for Φ.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Filter Topology
open scoped ContDiff

namespace Geometry

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
  {S : Set X} {M : ℝ}

lemma moving_eval {T : X → E → E} (hT : ∀ x ∈ S, Lip (T x) M)
    (h : ∀ z, ContinuousOn (fun x => T x z) S) {v : X → E} (hv : ContinuousOn v S) :
    ContinuousOn (fun x => T x (v x)) S := by
  intro x hx
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (hv x hx).tendsto
  have h₂ := tendsto_iff_dist_tendsto_zero.mp (h (v x) x hx).tendsto
  have hlim := (h₁.const_mul M).add h₂
  rw [mul_zero,zero_add] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (dist_triangle (T y (v y)) (T y (v x)) (T x (v x))).trans
    (add_le_add ((hT y hy).bound _ _) le_rfl)

lemma inverse_eval {T : X → E ≃ₜ E} (hT : ∀ x ∈ S, Lip (⇑(T x).symm) M)
    (h : ∀ z, ContinuousOn (fun x => T x z) S) (z : E) :
    ContinuousOn (fun x => (T x).symm z) S := by
  intro x hx
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (h ((T x).symm z) x hx).tendsto
  have hlim := h₁.const_mul M
  simp only [Homeomorph.apply_symm_apply,mul_zero] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have he := (hT y hy).bound (T y ((T x).symm z)) z
  rw [Homeomorph.symm_apply_apply,dist_comm] at he
  exact he

namespace Data
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {a : Atlas Y} {δ : ℝ} {η ε : X → ℝ} {g : X → Y → Y}
  (b : ∀ x, Data a δ (η x) (ε x) (g x))

lemma cumulative_eval (hg : ∀ z, ContinuousOn (fun x => g x z) S)
    (i : Fin (a.m+1)) (z : Y) : ContinuousOn (fun x => (b x).Q i z) S := by
  simp only [Data.value]
  exact continuousOn_const.add (continuousOn_const.smul (hg z))

omit [TopologicalSpace X] in
lemma cumulative_lips (i : Fin (a.m+1)) (x : X) :
    Lip (⇑((b x).Q i)) 2 ∧ Lip (⇑((b x).Q i).symm) 2 := by
  have h : 1 + 2*ε x ≤ 2 := by linarith [(b x).εsmall]
  exact ⟨((b x).Q_lip i).1.mono h,((b x).Q_lip i).2.mono h⟩

lemma product_eval (hδ : 0 ≤ δ) (hg : ∀ z, ContinuousOn (fun x => g x z) S)
    (z : Y) (j : ℕ) (hj : j ≤ a.m) : ContinuousOn (fun x => (b x).Φ j z) S := by
  induction j with
  | zero => exact continuousOn_const
  | succ j ih =>
    let i : Fin a.m := ⟨j,hj⟩
    let A := affine hδ (a.p i)
    have h₁ : ContinuousOn (fun x => A.symm ((b x).Φ j z)) S :=
      A.symm.continuous.comp_continuousOn (ih (by omega))
    have h₂ : ContinuousOn (fun x => ((b x).Q i.castSucc).symm (A.symm ((b x).Φ j z))) S := by
      apply moving_eval (T:=fun x => ⇑((b x).Q i.castSucc).symm)
        (fun x _ => (cumulative_lips b _ x).2) _ h₁
      exact inverse_eval (T:=fun x => (b x).Q i.castSucc)
        (fun x _ => (cumulative_lips b _ x).2) (cumulative_eval b hg _)
    have h₃ := moving_eval (T:=fun x => ⇑((b x).Q i.succ))
      (fun x _ => (cumulative_lips b _ x).1) (cumulative_eval b hg _) h₂
    apply (A.continuous.comp_continuousOn h₃).congr
    intro x _
    change (b x).Φ (i.val+1) z = _
    rw [(b x).step i,Homeomorph.trans_apply,(b x).global_affine]
    rfl

lemma corrected_eval (hδ : 0 ≤ δ) (hg : ∀ z, ContinuousOn (fun x => g x z) S)
    {y : Y → Y} (hy : Continuous y) (z : Y) :
    ContinuousOn (fun x => ((b x).Φ a.m z - z) + y ((b x).Φ a.m z)) S := by
  have h := product_eval b hδ hg z a.m le_rfl
  exact (h.sub continuousOn_const).add (hy.comp_continuousOn h)

end Data
end Geometry

namespace Concrete
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {σ : Scale} {η ε : Jet I → ℝ}
  {g : Jet I → Space I → Space I} {y : Space I → Space I}

theorem step_continuous (b : ∀ h, Data a σ.δ (η h) (ε h) (g h))
    (hy : ContDiff ℝ ∞ y) (hs : WithinOne y)
    (B : Bounds σ (q μ σ.s) (step b hy hs))
    (hd : Module.finrank ℝ (Space I)+2 ≤ 2*σ.s)
    (hg : ∀ p, ContinuousOn (fun h => g h p) {v | q μ σ.s 0 v ≤ B.β}) :
    ContinuousOn (step b hy hs) {v | q μ σ.s 0 v ≤ B.β} :=
  continuity_of_evaluation B hd (fun p => corrected_eval b σ.hd.le hg hy.continuous p)

end Concrete
end HaefligerThurston.Factor
