import FiniteCritical.AverageComposition
import FiniteCritical.SpectralLocal
import FiniteCritical.ControlBounds

/-!
Conjugated increments stay in the smaller chart. Their Hilbert coordinates
are compared to the actual half-density representation on scalar L².
-/
noncomputable section

namespace Critical.Average

open FiniteOrderTools.Rapid
open MeasureTheory Set Equiv Metric Spectral
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {a b R : ℝ} {f : Perm E} {g : E ≃ₜ E}

abbrev offset (f : Perm E) : E → E := (f : E → E) - id

omit [NormedSpace ℝ E] in
theorem offset_off {K : Set E} (hf : Shift.Supported K f) (x : E) (hx : x ∉ K) :
    offset f x = 0 := sub_eq_zero.mpr (hf x hx)

omit [NormedSpace ℝ E] in
theorem perm_offset (f : Perm E) : id + offset f = (f : E → E) :=
  add_sub_cancel _ _

def homeo (hf : Small r R a f) : E ≃ₜ E :=
  ⟨f, hf.regular.continuous, hf.back.continuous⟩

def conjugate (g : E ≃ₜ E) (f : Perm E) : Perm E :=
  g.toEquiv * f * g.toEquiv⁻¹

omit [NormedSpace ℝ E] in
theorem conjugate_apply (g : E ≃ₜ E) (f : Perm E) (x : E) :
    conjugate g f x = g (f (g.symm x)) := rfl

omit [NormedSpace ℝ E] in
theorem offset_conjugate (g : E ≃ₜ E) (f : Perm E) :
    offset (conjugate g f) = (g : E → E) ∘ (id + offset f) ∘ (g.symm : E → E) - id := by
  rw [perm_offset]; rfl

theorem good_actor (hg : Good r b g) : Actor 4 g.toEquiv := by
  refine ⟨?_, hg.smooth, hg.inverse⟩
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  exact hg.outside _ (le_of_not_ge hx)

theorem conjugate_supp (hg : Good r b g) (hb : b ≤ 1/32)
    (hf : Shift.Supported (closedBall (0:E) (3/8)) f) :
    Shift.Supported (closedBall (0:E) (1/2)) (conjugate g f) := by
  intro x hx
  have ho : g.symm x ∉ closedBall (0:E) (3/8) := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    intro h
    have hnorm := norm_le_norm_sub_add x (g.symm x)
    rw [norm_sub_rev] at hnorm
    linarith [hg.inverse_moves x]
  rw [conjugate_apply, hf _ ho, g.apply_symm_apply]

def actorCost (r : ℕ) : ℝ :=
  (r.factorial * (Calculus.cost r + 1) * 2^r + Calculus.cost r) + 1

theorem actorCost_ge (r : ℕ) : 1 ≤ actorCost r := by
  have := Calculus.cost_nonneg r
  unfold actorCost
  exact le_add_of_nonneg_left (by positivity)

theorem conjugate_size (hg : Good r b g) (hb : b ≤ 1/32)
    (hf : Small r (3/8) a f) (ha : a ≤ 1) :
    Size (offset (conjugate g f)) r (actorCost r * a) := by
  have hg' : ContDiff ℝ (r+1 : ℕ) (g : E → E) := hg.smooth.of_le (by simp)
  have hh' : ContDiff ℝ r (g.symm : E → E) := hg.inverse.of_le (by simp)
  have hs := Calculus.size_mono hg.inverse_size (Nat.le_succ r) le_rfl
  have hc := Calculus.cost_nonneg r
  have hn := hf.nonneg
  intro x n hn'
  have he := Calculus.conjugation_jet (h := (g.symm : E → E)) hn' hg' hh'
    (hf.regular.sub contDiff_id) g.apply_symm_apply hg.forward_size (hs x)
    (hf.size _) (by linarith) ha
  rw [offset_conjugate]
  refine (norm_le_norm_sub_add _ (iteratedFDeriv ℝ n (offset f) (g.symm x))).trans ?_
  refine (add_le_add he (hf.size _ n hn')).trans ?_
  let A := r.factorial * (Calculus.cost r + 1) * 2^r + Calculus.cost r
  calc
    A * (b / 4) * a + a ≤ A * 1 * a + a :=
      add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : b/4 ≤ 1) (by unfold A; positivity)) hn) _
    _ = actorCost r * a := by unfold actorCost A; ring

theorem conjugate_small (hg : Good r b g) (hb : b ≤ 1/32)
    (hf : Small r (3/8) a f) (ha : a ≤ 1) :
    Small r (1/2) (actorCost r * a) (conjugate g f) := by
  have hg' : ContDiff ℝ r (g : E → E) := hg.smooth.of_le (by simp)
  have hh' : ContDiff ℝ r (g.symm : E → E) := hg.inverse.of_le (by simp)
  exact ⟨conjugate_supp hg hb hf.supp, hg'.comp (hf.regular.comp hh'),
    hg'.comp (hf.back.comp hh'), conjugate_size hg hb hf ha⟩

variable [FiniteDimensional ℝ E]

theorem regular (hf : Small r R a f) : Regular r (offset f) := by
  let := FiniteDimensional.proper ℝ E
  refine ⟨hf.regular.sub contDiff_id, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:E) R) ?_⟩
  exact Function.support_subset_iff'.mpr (offset_off hf.supp)

theorem near_error (hr : 1 ≤ r) (hg : Good r b g) (hb : b ≤ 1/32)
    (hf : Small r (3/8) a f) (ha : a ≤ 1)
    (j : Index E r) (x : E) :
    ‖coord j (offset (conjugate g f)) x -
      Real.sqrt |(fderiv ℝ (g.symm : E → E) x).det| * coord j (offset f) (g.symm x)‖ ≤
    Calculus.jacobianCost E r * b * a := by
  have hg' : ContDiff ℝ (r+1 : ℕ) (g : E → E) := hg.smooth.of_le (by simp)
  have hh' : ContDiff ℝ r (g.symm : E → E) := hg.inverse.of_le (by simp)
  have hn : 0 ≤ b := by linarith [Calculus.size_nonneg hg.forward_size]
  have he := Calculus.halfJacobian hr (Nat.le_of_lt_succ j.1.isLt) hg' hh'
    (hf.regular.sub contDiff_id) g.apply_symm_apply
    (Calculus.size_mono hg.forward_size le_rfl (by linarith : b/4 ≤ b))
    (Calculus.size_mono hg.inverse_size (Nat.le_succ r) (by linarith : b/4 ≤ b)) hf.size
    (by linarith) ha x
  rw [offset_conjugate]
  unfold coord Probe.value
  rw [← smul_eq_mul, ← map_smul, ← map_sub]
  exact (j.2.val.read_le _).trans he

end Critical.Average
