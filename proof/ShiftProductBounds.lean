import ShiftProduct

/-!
# Polynomial jet bounds in the presence of passive variables

The planar estimates hold with unchanged constants on the product
with an identity map, using the product norm.
-/

noncomputable section
namespace HaefligerThurston.Shifts.Product
open Set Metric Filter Topology
open HaefligerThurston.Rapid HaefligerThurston.Slots
open scoped ContDiff

section Projection

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma projected (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : F → G}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using (show ‖L‖ ^ k ≤ 1 from pow_le_one₀ (norm_nonneg L) hL)

lemma direct_bound (g : Diff Plane) {x : Plane × E} (hx : ‖x.2‖ ≤ 1)
    {k : ℕ} {B : ℝ} (hB : 1 ≤ B) (hg : ‖iteratedFDeriv ℝ k (act g) x.1‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun y : Plane × E => (g • y.1,y.2)) x‖ ≤ B := by
  let L := ContinuousLinearMap.fst ℝ Plane E
  let K := ContinuousLinearMap.snd ℝ Plane E
  have h₁ : ‖iteratedFDeriv ℝ k (act g ∘ L) x‖ ≤ B :=
    (projected L (ContinuousLinearMap.norm_fst_le ..) (smooth g) k x).trans hg
  have h₂ : ‖iteratedFDeriv ℝ k (id ∘ K) x‖ ≤ B := by
    apply (projected K (ContinuousLinearMap.norm_snd_le ..) contDiff_id k x).trans
    apply le_trans _ hB
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]; exact hx
    | succ k => exact id_bound _ (by omega) _
  change ‖iteratedFDeriv ℝ k (fun y => ((act g ∘ L) y,(id ∘ K) y)) x‖ ≤ B
  rw [iteratedFDeriv_prodMk ((smooth g).comp L.contDiff).contDiffAt
    (contDiff_id.comp K.contDiff).contDiffAt (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans hB)
  intro v
  rw [Prod.norm_def]
  exact max_le
    (((iteratedFDeriv ℝ k (act g ∘ L) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (((iteratedFDeriv ℝ k (id ∘ K) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity)))

end Projection

def bound (n : ℕ) (i : Index) : ℝ := n.factorial * mass i ^ (2*n)
lemma bound_one (n : ℕ) (i : Index) : 1 ≤ bound n i :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n)
    (one_le_pow₀ (mass_one _))

lemma bound_moderate (n : ℕ) :
    Moderate (fun i : Index => Real.log (↑(i.1+i.2) + (1:ℝ))) (bound n) :=
  (Moderate.const _ (Nat.cast_nonneg n.factorial)).mul (mass_moderate.pow (2*n))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma translate_local (i : Index) {x : Plane × E} (hx : x.2 ∈ ball (0:E) 1) :
    act (translated E i) =ᶠ[𝓝 x] (fun y => (shift i • y.1,y.2)) := by
  filter_upwards [continuous_snd.continuousAt (x:=x) (isOpen_ball.mem_nhds hx)] with y hy
  exact translate_eq E i hy

lemma inverse_local (i : Index) {x : Plane × E} (hx : x.2 ∈ ball (0:E) 1) :
    act (translated E i)⁻¹ =ᶠ[𝓝 x] (fun y => ((shift i)⁻¹ • y.1,y.2)) := by
  filter_upwards [continuous_snd.continuousAt (x:=x) (isOpen_ball.mem_nhds hx)] with y hy
  exact translate_inv E i hy

theorem translate_bound (i : Index) (n : ℕ) {x : Plane × E} (hx : x ∈ target E) :
    At (act (translated E i)) n x (bound n i) := by
  have h₁ := shift_at i n (rect_active hx.1)
  have h₂ : ‖x.2‖ ≤ 1 := mem_closedBall_zero_iff.mp (ball_subset_closedBall hx.2)
  intro k hk
  rw [((translate_local i hx.2).iteratedFDeriv ℝ k).eq_of_nhds]
  exact direct_bound _ h₂ (bound_one _ _) (h₁ k hk)

theorem inverse_bound (i : Index) (n : ℕ) {x : Plane × E} (hx : x ∈ target E) :
    At (act (translated E i)⁻¹) n (translated E i • x) (bound n i) := by
  have h₁ := shift_inv_at i n (rect_active hx.1)
  let q : Plane × E := (shift i • x.1,x.2)
  have h₂ : ‖q.2‖ ≤ 1 := mem_closedBall_zero_iff.mp (ball_subset_closedBall hx.2)
  have hq : q.2 ∈ ball (0:E) 1 := hx.2
  rw [translate_eq E i hx.2]
  intro k hk
  rw [((inverse_local i hq).iteratedFDeriv ℝ k).eq_of_nhds]
  exact direct_bound _ h₂ (bound_one _ _) (h₁ k hk)

end HaefligerThurston.Shifts.Product
