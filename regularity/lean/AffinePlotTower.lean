import AffinePlotScale
import AffinePlotRecover

/-!
# The initial tower bounds for a smooth compactly supported cycle

For arbitrary A > 0 and W > 2pA, dyadic staircase subdivision gives
a normalized bar cycle of width at most exp(WT) and relative diameter
at most exp(-AT) through any prescribed fixed finite jet order. Its
actual affine lift is homologous to the input in ordinary smooth chains.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Real Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p b r N : ℕ} {δ ε A W : ℝ}

omit [FiniteDimensional ℝ E] in
lemma Tight.enlarge {σ : Plot E p} (h : Tight b r δ σ) (hd : δ ≤ ε) : Tight b r ε σ :=
  ⟨h.1,fun t s => (h.2 t s).trans hd⟩

theorem dyadic_control (v : Chain E p) (hb : ∀ σ ∈ v.support, Bounded b σ)
    (hA : 0 < A) (hW : 2*p*A < W) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      ((costChain v * 2^(p*depth A T) : ℕ) : ℝ) ≤ exp (W*T) ∧
      Built atom (Tight b (max r 1) (exp (-A*T))) (costChain v * 2^(p*depth A T))
        (split p (depth A T) v) := by
  obtain ⟨C,hC,h⟩ := chain_rate v hb (max r 1)
  filter_upwards [depth_count p (costChain v) hA hW,depth_size p C hA] with T h₁ h₂
  exact ⟨h₁,(tight_chain h hC _).enlarge (fun _ hσ => hσ.enlarge h₂)⟩

lemma Input.close {v : Fin (p+1) → Diff E} (h : Input b (max r 1) δ v) (hd : δ ≤ 1/4) :
    Close v := fun i j => (gauge_mono _ (le_max_right ..)).trans ((h.2.2 i j).trans hd)

lemma Input.initial {v : Fin (p+1) → Diff E} (h : Input b (max r 1) δ v) (hd : δ ≤ 1/4) :
    v (Fin.last p) = 1 ∧ (∀ i, Inside (v i).val b) ∧
    (∀ i j, Rapid.gauge (v i * (v j)⁻¹) 1 ≤ δ) ∧ (∀ i, Rapid.gauge (v i) r ≤ 1) :=
  ⟨h.1,h.2.1,fun i j => (gauge_mono _ (le_max_right ..)).trans (h.2.2 i j),
    fun i => (gauge_mono _ (le_max_left ..)).trans ((h.gauge i).trans (hd.trans (by norm_num)))⟩

/-- The requested local normalized cycle at any sufficiently late initial
time. The support bound b is fixed in advance. -/
theorem tower_input (v : Chain E (p+1)) (hv : differential p v = 0)
    (hb : ∀ σ ∈ v.support, Bounded b σ)
    (hA : 0 < A) (hW : 2*((p+1:ℕ):ℝ)*A < W) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ (z : Bar (Diff E)) (N : ℕ),
      (N:ℝ) ≤ exp (W*T) ∧ exp (-A*T) ≤ 1/4 ∧
      Built (bar (n:=p+1)) (Input b (max r 1) (exp (-A*T))) N z ∧
      barBoundary z = 0 ∧
      ∃ u : Chain E (p+2), differential (p+1) u = liftBar (p+1) z - v := by
  filter_upwards [dyadic_control v hb hA hW r,depth_small hA] with T h hd
  have ht := fun σ hσ => (h.2.support σ hσ).thin (le_max_right ..) hd
  exact ⟨_,_,h.1,hd,vertexRead_built h.2,mesh_lift_cycle v hv _ ht⟩

/-- When a normalized input already satisfies the smallness conditions,
the lift has exactly the given vertex evaluation. -/
theorem evaluated_lift {z : Bar (Diff E)}
    (h : Built (bar (n:=p)) (Input b (max r 1) δ) N z) (hd : δ ≤ 1/4) :
    vertexRead p (liftBar p z) = z := by
  induction h with
  | zero => rw [map_zero,map_zero]
  | atom h => exact read_lift (h.close hd)
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | le _ _ ih => exact ih

theorem lifted_boundary {z : Bar (Diff E)}
    (h : Built (bar (n:=p+1)) (Input b (max r 1) δ) N z) (hd : δ ≤ 1/4) :
    differential p (liftBar (p+1) z) = liftBar p (barBoundary z) := by
  induction h with
  | zero => simp
  | atom h => exact lift_boundary (h.close hd)
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | le _ _ ih => exact ih

end HaefligerThurston.AffinePlot.Stairs
