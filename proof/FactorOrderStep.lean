import FactorAuxiliary

/-!
# A one-order advance for the transport norms

The low estimates in this induction are through a fixed order above the C² embedding threshold.
All constants for higher orders are selected before the scale and
the input. A positive slack in the norm budget is sent to zero.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open MeasureTheory Set Metric Coordinates Partitions Filter
open scoped ContDiff Topology

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}
  {B K : Set (Space I)} {r : ℕ} {M J U : ℝ}

def bottom (I : Type*) [Fintype I] := Fintype.card I + 4

def budget (r : ℕ) (g : Space I → Space I) := total μ (max r (2*bottom I)) g

/-- Local data with a common compact support for the remainders.
The inner displacement excludes the fixed affine inverse. -/
structure Low (b : Data a δ η ε g) (B K : Set (Space I)) (M J U : ℝ) where
  u : Fin a.m → Space I → Space I
  small : ε ≤ 1/4
  derivative : ∀ i x, ‖fderiv ℝ (b.T i) x‖ ≤ M
  jacobian : ∀ i x, |(fderiv ℝ (b.T i).symm x).det| ≤ J
  support : ∀ x ∉ B, g x = 0
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  vanishes : ∀ i x, x ∉ B → u i x = 0
  outside : ∀ i x, x ∉ K → b.T i x ∉ B
  affine : ∀ i d, 2 ≤ d → ∀ x, iteratedFDeriv ℝ d (b.T i) x = iteratedFDeriv ℝ d (u i) x
  low_u : ∀ i x, ‖components I (u i) 2 x‖ ≤ min 1 (U * budget μ (bottom I) g)
  low_ψ : ∀ (i : Fin a.m) x, ‖components I (a.ψ i.val • g) 2 x‖ ≤ min 1 (U * budget μ (bottom I) g)
  low_ρ : ∀ i x, ‖components I (a.ρ i • g) 2 x‖ ≤ min 1 (U * budget μ (bottom I) g)
  base : ∀ i, orderNorm μ (bottom I) (u i) ≤ U * budget μ (bottom I) g

omit [μ.IsAddHaarMeasure] in
lemma total_mono {r s : ℕ} (hrs : r ≤ s) (g : Space I → Space I) :
    total μ r g ≤ total μ s g :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => order_nn ..)

omit [μ.IsAddHaarMeasure] in
lemma budget_mono {r s : ℕ} (hrs : r ≤ s) (g : Space I → Space I) :
    budget μ r g ≤ budget μ s g := total_mono μ (max_le_max hrs le_rfl) g

omit [μ.IsAddHaarMeasure] in
lemma total_budget (r : ℕ) (g : Space I → Space I) : total μ r g ≤ budget μ r g :=
  total_mono μ (le_max_left ..) g

namespace Low
variable {b : Data a δ η ε g} (z : Low μ b B K M J U)

include z
omit [μ.IsAddHaarMeasure] in
lemma order_eq (hr : 2 ≤ r) (i : Fin a.m) :
    orderNorm μ r (z.u i) = orderNorm μ r (b.T i) := by
  unfold orderNorm
  rw [components_eq (z.smooth i),components_eq (b.T_smooth i).1]
  simp_rw [Function.comp_apply,z.affine i r hr]

omit [μ.IsAddHaarMeasure] in
lemma to_layer (hr : 3 < r) {H : ℝ} (hH : 0 < H)
    (h0 : total μ (r-1) g ≤ H) (hl : U * budget μ (bottom I) g ≤ H)
    (ht : ∀ i, orderNorm μ (r-1) (b.T i) ≤ H)
    (hp : ∀ i : Fin a.m, orderNorm μ (r-1) (a.ψ i.val • g) ≤ H)
    (hf : ∀ i, orderNorm μ (r-1) (a.ρ i • g) ≤ H) :
    b.LayerBounds μ B K r M J H := by
  refine ⟨h0,?_⟩
  intro i
  have hu : orderNorm μ (r-1) (z.u i) ≤ H := (z.order_eq μ (by omega) i).le.trans (ht i)
  have hlow : min 1 (U * budget μ (bottom I) g) ≤ min 1 H := min_le_min le_rfl hl
  have hctrl (φ : Space I → ℝ) (hc : ContDiff ℝ ∞ φ)
      (h2 : ∀ x, ‖components I (φ • g) 2 x‖ ≤ min 1 (U * budget μ (bottom I) g))
      (hh : orderNorm μ (r-1) (φ • g) ≤ H) :
      Controls μ B K r M J (min 1 H) H (φ • g) (z.u i) (b.T i) := by
    exact ⟨lt_min zero_lt_one hH,min_le_left ..,min_le_right ..,hc.smul b.smooth,
      z.smooth i,(b.T_smooth i).1,(b.T_smooth i).2,
      fun x hx => show φ x • g x = 0 by rw [z.support x hx,smul_zero],
      z.vanishes i,z.outside i,fun x => (h2 x).trans hlow,fun x =>
        (z.low_u i x).trans hlow,hh,hu,z.derivative i,z.jacobian i,z.affine i⟩
  exact ⟨z.u i,min 1 H,hctrl _ (a.ψ_contDiff _) (z.low_ψ i) (hp i),
    hctrl _ (a.smooth _) (z.low_ρ i) (hf i)⟩

end Low

/-- A derivative estimate that holds uniformly over the input data. -/
def AtOrder (a : Atlas (Space I)) (B K : Set (Space I)) (M J U : ℝ) (r : ℕ) (D : ℝ) :=
  ∀ {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g),
    Low μ b B K M J U → ∀ i, orderNorm μ r (b.T i) ≤ D * budget μ r g

theorem lower_step (hB : IsCompact B) (hK : IsCompact K)
    (hr : bottom I < r) (hM : 1 ≤ M) (hJ : 1 ≤ J) (hU : 0 ≤ U) {D : ℝ} (hD : 0 ≤ D)
    (ht : AtOrder μ a B K M J U (r-1) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ η ε : ℝ} {g : Space I → Space I}
      (b : Data a δ η ε g), Low μ b B K M J U →
      size μ (b.lower r) ≤ C * budget μ (r-1) g := by
  choose c hc hp using fun i : Fin a.m => cutoff_norm μ (a.ψ_contDiff i.val)
    (a.ψ_compact i.val) (r-1)
  choose d hd hf using fun i : Fin a.m => cutoff_norm μ (a.smooth i)
    (a.rho_compact i) (r-1)
  let L := 1 + U + D + (∑ i, c i) + ∑ i, d i
  have hcs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hc i)
  have hds := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hd i)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨E,hE,he⟩ := lower_bound μ a hB hK (show 3 < r by unfold bottom at hr; omega) hM hJ
  refine ⟨E*L,mul_nonneg hE hL.le,?_⟩
  intro δ η ε g b z
  have hn : 0 ≤ budget μ (r-1) g := total_nn ..
  have hslack (t : ℝ) (h : 0 < t) : size μ (b.lower r) ≤ E*L*(budget μ (r-1) g+t) := by
    rw [mul_assoc]
    apply he b
    have hmul {x : ℝ} (_hx : 0 ≤ x) (hx' : x ≤ L) :
        x * budget μ (r-1) g ≤ L * (budget μ (r-1) g + t) :=
      mul_le_mul hx' (le_add_of_nonneg_right h.le) hn hL.le
    apply z.to_layer μ (by unfold bottom at hr; omega) (by positivity)
    · apply (total_budget μ (r-1) g).trans
      simpa only [one_mul] using hmul zero_le_one (show 1 ≤ L by unfold L; linarith)
    · exact (mul_le_mul_of_nonneg_left (budget_mono μ (by omega : bottom I ≤ r-1) g) hU).trans
        (hmul hU (by unfold L; linarith))
    · exact fun i => (ht b z i).trans (hmul hD (by unfold L; linarith))
    · intro i
      apply (hp i g b.smooth b.g_compact).trans
        ((mul_le_mul_of_nonneg_left (total_budget μ _ _) (hc i)).trans (hmul (hc i) ?_))
      unfold L
      linarith [Finset.single_le_sum (f := c) (fun i _ => hc i) (Finset.mem_univ i)]
    · intro i
      apply (hf i g b.smooth b.g_compact).trans
        ((mul_le_mul_of_nonneg_left (total_budget μ _ _) (hd i)).trans (hmul (hd i) ?_))
      unfold L
      linarith [Finset.single_le_sum (f := d) (fun i _ => hd i) (Finset.mem_univ i)]
  have hlim : Tendsto (fun t => E*L*(budget μ (r-1) g+t)) (𝓝[>] 0)
      (𝓝 (E*L*budget μ (r-1) g)) := by
    simpa using (show Continuous (fun t => E*L*(budget μ (r-1) g+t)) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hslack t ht)

end HaefligerThurston.Factor.Geometry.Data
