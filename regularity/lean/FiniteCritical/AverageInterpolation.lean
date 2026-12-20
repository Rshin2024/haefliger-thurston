import FiniteCritical.AverageChoice
import FiniteCritical.PackInverse

/-!
Interpolation by actual diffeomorphisms and the two scales needed for (9).
The extra identity factors after time m only totalize the natural time index.
-/
noncomputable section
namespace Critical.Average
open FiniteOrderTools.Rapid
open MeasureTheory Set Equiv Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r k m : ℕ} {a b η : ℝ} {H : Perm E}

private theorem scale_size {u : E → E} (hu : ContDiff ℝ r u)
    (hs : Size u r a) {t : ℝ} (ht : 0 ≤ t) : Size (t • u) r (t*a) := by
  intro x n hn
  rw [iteratedFDeriv_const_smul_apply (Calculus.lower hu hn).contDiffAt, norm_smul,
    Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hs x n hn) ht

private theorem scale_pull (hk : k ≤ r) (hu : Small k (3/8) a H)
    {Q : Perm E} (hQ : Small r (3/8) b Q) (hb : b ≤ 1) (hm : 0 < m) :
    Size (((m:ℝ)⁻¹ • offset H) ∘ (Q : E → E)) k (growth r * a / m) := by
  have hq : ContDiff ℝ k (Q : E → E) := Calculus.lower hQ.regular hk
  have hi : ContDiff ℝ k (offset H) := hu.regular.sub contDiff_id
  have hmi : 0 ≤ (m:ℝ)⁻¹ := by positivity
  have hu' := scale_size hi hu.size hmi
  have ho := Calculus.size_mono hQ.size hk hb
  have hc : (1 + Calculus.cost k * 1) ≤ growth r := by
    rw [mul_one]
    exact add_le_add_right (Calculus.cost_mono hk) _
  intro x
  have hs : ContDiff ℝ k ((m:ℝ)⁻¹ • offset H) := contDiff_const.smul hi
  refine (Calculus.comp hs hq (hu' _) (ho x) le_rfl).mono le_rfl ?_
  exact (mul_le_mul_of_nonneg_left hc (mul_nonneg hmi hu.nonneg)).trans
    (le_of_eq (by ring))

private def time (m j : ℕ) : ℝ := (min j m : ℕ) / (m : ℝ)

private theorem time_mem (hm : 0 < m) (j : ℕ) : 0 ≤ time m j ∧ time m j ≤ 1 := by
  unfold time
  refine ⟨by positivity, (div_le_one (by positivity : 0 < (m:ℝ))).mpr ?_⟩
  exact_mod_cast min_le_right j m

private theorem time_diff (j : ℕ) (hj : j < m) :
    time m (j+1) - time m j = (m:ℝ)⁻¹ := by
  unfold time
  rw [min_eq_left hj, min_eq_left hj.le, Nat.cast_succ, ← sub_div, add_sub_cancel_left,
    one_div]

private theorem increment_formula {Q : ℕ → Perm E}
    (h : ∀ j, offset (Q j) = time m j • offset H) (j : ℕ) (hj : j < m) :
    offset (Q (j+1) * (Q j)⁻¹) = ((m:ℝ)⁻¹ • offset H) ∘ ((Q j).symm : E → E) := by
  have he : offset (Q (j+1)) - offset (Q j) = (m:ℝ)⁻¹ • offset H := by
    rw [h, h, ← sub_smul, time_diff j hj]
  rw [← he]
  funext x
  change Q (j+1) ((Q j).symm x) - x =
    (Q (j+1) ((Q j).symm x) - (Q j).symm x) - (Q j ((Q j).symm x) - (Q j).symm x)
  rw [sub_sub_sub_cancel_right, Equiv.apply_symm_apply]

variable [FiniteDimensional ℝ E] [Nontrivial E]

private theorem times (hr : 1 ≤ r) (hH : Small r (3/8) a H)
    (hs : 2 * Calculus.cost r * a ≤ 1) (hm : 0 < m) :
    ∃ Q : ℕ → Perm E, Q 0 = 1 ∧ Q m = H ∧
      ∀ j, offset (Q j) = time m j • offset H ∧ Small r (3/8) a (Q j) := by
  let := FiniteDimensional.complete ℝ E
  have hlt : a < 1 := by
    have h' := mul_le_mul_of_nonneg_right (Calculus.cost_ge r) hH.nonneg
    linarith
  have make (j : ℕ) : ∃ y : Perm E,
      offset y = time m j • offset H ∧ Small r (3/8) a y := by
    have hu : ContDiff ℝ r (offset H) := hH.regular.sub contDiff_id
    obtain ⟨hlo,hhi⟩ := time_mem hm j
    have hsize := (scale_size hu hH.size hlo).mono le_rfl
      (mul_le_of_le_one_left hH.nonneg hhi)
    obtain ⟨y,eq,d,e⟩ := Pack.small_perm hr (contDiff_const.smul hu) hsize hlt
    have eq' : offset y = time m j • offset H := eq
    refine ⟨y,eq',?_,d,e,show Size (offset y) r a from (eq'.symm ▸ hsize)⟩
    intro x hx
    apply sub_eq_zero.mp
    change offset y x = 0
    rw [eq', Pi.smul_apply, offset_off hH.supp x hx, smul_zero]
  choose Q he hsQ using make
  refine ⟨Q, ?_, ?_, fun j => ⟨he j,hsQ j⟩⟩
  · have eq : offset (Q 0) = 0 := by rw [he]; simp [time]
    ext x
    exact sub_eq_zero.mp (congrFun eq x)
  · have eq : offset (Q m) = offset H := by
      rw [he, time, min_self, div_self (by positivity), one_smul]
    ext x
    exact sub_left_inj.mp (show Q m x - x = H x - x from congrFun eq x)


/-- Interpolation used between (6) and (7). The estimates also hold for r=1. -/
theorem increments (hr : 1 ≤ r) (hH : Small r (3/8) a H)
    (hs : 2 * Calculus.cost r * a ≤ 1) (hm : 0 < m)
    (hl : Small (r-1) (3/8) (η*a) H) :
    ∃ u Q : ℕ → Perm E, Q 0 = 1 ∧ Q m = H ∧
      (∀ j < m, u j * Q j = Q (j+1)) ∧
      (∀ j, Small r (3/8) (growth r * a / m) (u j)) ∧
      (∀ j, Size (offset (u j)) (r-1) (η * (growth r * a / m))) := by
  obtain ⟨Q,h0,hend,hq⟩ := times hr hH hs hm
  let u := fun j => if j < m then Q (j+1) * (Q j)⁻¹ else (1 : Perm E)
  have hj (j : ℕ) (hj : j < m) :
      offset (u j) = ((m:ℝ)⁻¹ • offset H) ∘ ((Q j).symm : E → E) := by
    simp only [u, ite_eq_left hj]
    exact increment_formula (fun i => (hq i).1) j hj
  have hg := zero_le_one.trans (growth_ge r)
  have ha := hH.nonneg
  refine ⟨u,Q,h0,hend,?_,?_,?_⟩
  · intro j h
    simp only [u, ite_eq_left h, inv_mul_cancel_right]
  · intro j
    by_cases h : j < m
    · have h1 := (hq (j+1)).2
      have h2 := (hq j).2.inv hs
      have hsize : Size (offset (u j)) r (growth r * a / m) := by
        rw [hj j h]
        exact scale_pull le_rfl hH h2 hs hm
      refine ⟨?_,?_,?_,hsize⟩
      · simp only [u, ite_eq_left h]; exact h1.supp.mul h2.supp
      · simp only [u, ite_eq_left h]; exact h1.regular.comp h2.regular
      · simp only [u, ite_eq_left h]; exact h2.back.comp h1.back
    · simp only [u, ite_eq_right h]
      exact (Small.one _ _).mono le_rfl (by positivity)
  · intro j
    have e : η * (growth r * a / m) = growth r * (η*a) / m := by ring
    rw [e]
    by_cases h : j < m
    · rw [hj j h]
      exact scale_pull (Nat.sub_le _ _) hl ((hq j).2.inv hs) hs hm
    · simp only [u, ite_eq_right h]
      exact Calculus.size_mono (Small.one (E := E) (r-1) (3/8)).size le_rfl
        (div_nonneg (mul_nonneg hg hl.nonneg) (Nat.cast_nonneg _))

end Critical.Average
