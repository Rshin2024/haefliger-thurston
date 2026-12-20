import FiniteDirect.JointDyadic

/-!
# Relative uniformity from continuous spatial jets

Compactness applies to the relative maps as a whole family.
The affine bisection decreases the dyadic index by exactly one.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.JointOne

open Equiv Metric
open scoped unitInterval
open FiniteDirect Critical

variable {n k : ℕ} {R ε : ℝ} {z : Simplex n 1}

def based (z : Simplex n 1) : Component.Paths (E n) order :=
  ⟨z.property.perm base ∘ time.symm,by
    have e : time.symm 0 = base := time.symm_apply_eq.mpr rfl
    rw [Function.comp_apply,e,z.property.perm_self],
    (z.property.family base).precomp time.symm.continuous⟩

theorem based_ratio (z : Simplex n 1) (s t : Δ 1) :
    (based z).val (time t) * ((based z).val (time s))⁻¹ = z.property.perm s t := by
  change z.property.perm base (time.symm (time t)) *
    (z.property.perm base (time.symm (time s)))⁻¹ = _
  rw [time.symm_apply_apply,time.symm_apply_apply]
  exact Perm.ext (fun x => z.property.composition s base t x)

def Fine (z : Simplex n 1) (R ε : ℝ) (k : ℕ) : Prop :=
  ∀ s t, dist (time s) (time t) ≤ (1/2:ℝ)^k →
    Small order R ε (z.property.perm s t)

theorem reaches (z : Simplex n 1)
    (hR : ∀ a b x, R < ‖x‖ → z.val a b x = x) (he : 0 < ε) :
    ∃ k, Fine z R ε k := by
  have hs (t : I) : Shift.Supported (closedBall (0:E n) R) ((based z).val t) := by
    intro x hx
    exact hR base (time.symm t) x (by simpa only [mem_closedBall_zero_iff,not_le] using hx)
  obtain ⟨δ,hδ,h⟩ := Component.close_ratio (based z) hs he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨k,?_⟩
  intro s t hst
  rw [← based_ratio]
  exact h _ _ (by rw [dist_comm]; exact hst.trans_lt hk)

theorem Fine.child (h : Fine z R ε (k+1)) (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    Fine (facet (bisect z) i) R ε k := by
  intro s t hst
  have e : (facet (bisect z) i).property.perm s t = z.property.perm (halfMap i s) (halfMap i t) :=
    Perm.ext (fun _ => rfl)
  rw [e]
  apply h
  rw [half_dist i hi,pow_succ']
  exact mul_le_mul_of_nonneg_left hst (by norm_num)

theorem Fine.all (h : Fine z R ε 0) : ∀ t, Small order R ε (z.property.perm base t) := by
  intro t
  apply h
  rw [pow_zero]
  change dist (0:ℝ) (time t:ℝ) ≤ 1
  rw [dist_zero_left,Real.norm_of_nonneg (time t).property.1]
  exact (time t).property.2

end FiniteTransport.JointOne
