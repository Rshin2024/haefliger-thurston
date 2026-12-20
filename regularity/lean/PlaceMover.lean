import PlaceMove
import PlaceDerivative

/-!
# Concrete chart motion on a product

Each mover agrees with the reciprocal formula on the working set.
The local inverse formula is tested at the image of the same point,
which is where the derivative estimate for conjugation is needed.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts Set Metric Filter
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s K : ℝ} {z : ℝ × E}

def work (E : Type) [NormedAddCommGroup E] (K : ℝ) :=
  closedBall (0:ℝ) (1/2) ×ˢ closedBall (0:E) |K|

omit [NormedSpace ℝ E] in
lemma work_first (h : z ∈ work E K) : |z.1| ≤ 1/2 := by
  rw [← Real.norm_eq_abs]
  exact mem_closedBall_zero_iff.mp h.1

omit [NormedSpace ℝ E] in
lemma work_second (h : z ∈ work E K) : ‖z.2‖ ≤ |K| := mem_closedBall_zero_iff.mp h.2

lemma project_travel (h : 0 < 1+s*(1-z.1)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun p : ℝ × E => travel s p.1) z‖ ≤
      ‖iteratedFDeriv ℝ k (travel s) z.1‖ := by
  let L := ContinuousLinearMap.fst ℝ ℝ E
  let U := {x : ℝ | 0 < 1+s*(1-x)}
  have ho : IsOpen U := isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))
  have hv := ho.preimage L.continuous
  have hz : L z ∈ U := h
  have hz' : z ∈ L ⁻¹' U := hz
  have hf : ContDiffOn ℝ ∞ (travel s) U :=
    fun _ hx => (travel_smooth hx).contDiffWithinAt
  have he := L.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn hv.uniqueDiffOn hz
    (i:=k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hv hz',iteratedFDerivWithin_of_isOpen _ ho hz] at he
  change ‖iteratedFDeriv ℝ k (travel s ∘ L) z‖ ≤ _
  rw [he]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using (show ‖L‖ ^ k ≤ 1 from pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_fst_le ..))

lemma product_travel (h : 0 < 1+s*(1-z.1)) {B : ℝ} (hB : 1 ≤ B) {k : ℕ}
    (hc : ‖iteratedFDeriv ℝ (k+1) (travel s) z.1‖ ≤ B) :
    ‖iteratedFDeriv ℝ (k+1) (fun p : ℝ × E => (travel s p.1,p.2)) z‖ ≤ B := by
  have hf : ContDiffAt ℝ ∞ (fun p : ℝ × E => travel s p.1) z :=
    (travel_smooth h).comp z contDiffAt_fst
  have hp : ‖iteratedFDeriv ℝ (k+1) (Prod.snd : ℝ × E → E) z‖ ≤ 1 := by
    let L := ContinuousLinearMap.snd ℝ ℝ E
    change ‖iteratedFDeriv ℝ (k+1) (id ∘ L) z‖ ≤ _
    rw [L.iteratedFDeriv_comp_right contDiff_id z le_rfl]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    exact mul_le_one₀ (id_bound _ (by omega) _) (by positivity)
      (by simpa using (show ‖L‖ ^ (k+1) ≤ 1 from pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_snd_le ..)))
  rw [iteratedFDeriv_prodMk hf contDiffAt_snd (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans hB)
  intro v
  rw [Prod.norm_def]
  exact max_le
    (((iteratedFDeriv ℝ (k+1) (fun p : ℝ × E => travel s p.1) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((project_travel h _).trans hc) (by positivity)))
    (((iteratedFDeriv ℝ (k+1) Prod.snd z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hp.trans hB) (by positivity)))

variable [FiniteDimensional ℝ E]

def mover (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K s : ℝ) : Diff (ℝ × E) := by
  classical
  exact if h : 0 ≤ s then (mover_exists E K h).choose else 1

lemma mover_isotopy (hs : 0 ≤ s) :
    ∃ p, Isotopy (mover E K s) p (|K|+5) := by
  classical
  rw [mover,dite_eq_left hs]
  exact (mover_exists E K hs).choose_spec.1

lemma mover_eq (hs : 0 ≤ s) (hx : |z.1| < 1) (hy : ‖z.2‖ ≤ |K|+1) :
    mover E K s • z = (travel s z.1,z.2) := by
  classical
  rw [mover,dite_eq_left hs]
  exact (mover_exists E K hs).choose_spec.2 _ hx hy

lemma mover_on (hs : 0 ≤ s) (hz : z ∈ work E K) :
    act (mover E K s) z = (travel s z.1,z.2) :=
  mover_eq hs ((work_first hz).trans_lt (by norm_num))
    ((work_second hz).trans (le_add_of_nonneg_right zero_le_one))

lemma mover_local (hs : 0 ≤ s) (hz : z ∈ work E K) :
    act (mover E K s) =ᶠ[𝓝 z] fun p => (travel s p.1,p.2) := by
  have hx : |z.1| < 1 := (work_first hz).trans_lt (by norm_num)
  have hy : ‖z.2‖ < |K|+1 := by linarith [work_second hz]
  filter_upwards [continuous_fst.abs.continuousAt (x:=z) (gt_mem_nhds hx),
    continuous_snd.norm.continuousAt (x:=z) (gt_mem_nhds hy)] with y a b
  exact mover_eq hs a b.le

lemma mover_local_inv (hs : 0 ≤ s) (hz : z ∈ work E K) :
    act (mover E K s)⁻¹ =ᶠ[𝓝 (act (mover E K s) z)] fun p => (travel (-s) p.1,p.2) := by
  let g := mover E K s
  have e : Tendsto (act g⁻¹) (𝓝 (act g z)) (𝓝 z) := by
    have h := (smooth g⁻¹).continuous.continuousAt (x:=act g z)
    have hh := h.tendsto
    rwa [show act g⁻¹ (act g z) = z from inv_smul_smul _ _] at hh
  have hx : z.1 < 1 := (abs_lt.mp ((work_first hz).trans_lt (by norm_num : (1:ℝ)/2<1))).2
  filter_upwards [e.eventually (mover_local hs hz),
    e.eventually (continuous_fst.continuousAt (x:=z) (gt_mem_nhds hx))] with y hy he
  let x := act g⁻¹ y
  have ey : y = (travel s x.1,x.2) := (smul_inv_smul g y).symm.trans hy
  change x = _
  rw [ey,travel_inverse (show x.1 < 1 from he) hs]

end HaefligerThurston.Placement
