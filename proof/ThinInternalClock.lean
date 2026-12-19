import ThinInternalPassive
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The tilted track for a passive isotopy

A norm-one functional evaluates the actual position within the copy.
One smooth compact bump in the resulting scalar variable supplies the
two constant endpoint neighborhoods.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Real Filter Set Metric Tail Tail.Bar

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : Weight I}
  {u : I → ℝ → Equiv.Perm P} {p : ℕ}

lemma unit_direction (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [Nontrivial D] :
    ∃ v : D, ‖v‖ = 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0:D)
  refine ⟨‖x‖⁻¹ • x,?_⟩
  rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

namespace Track

variable (T : Track a b D) (L : D →L[ℝ] ℝ)

def clockBump : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def clock : Clock T.collar.val D := by
  let J : I → D →L[ℝ] ℝ := fun i => exp (T.collar.val i) • L
  have hm : Moderate T.collar.val (fun i => ‖J i‖) := by
    refine ⟨fun _ => norm_nonneg _,‖L‖,1,norm_nonneg _,zero_le_one,?_⟩
    intro i
    change ‖exp (T.collar.val i) • L‖ ≤ ‖L‖ * exp (1*T.collar.val i)
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,one_mul,mul_comm]
  have h := CostField.linear (w:=T.collar) clockBump.contDiff clockBump.hasCompactSupport J hm
  refine ⟨fun i => clockBump ∘ J i,fun _ _ => ⟨clockBump.nonneg,clockBump.le_one⟩,h.smooth,?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.norm (n+1)
  exact ⟨_,hc,fun i x _ k hk => he i x _ (Nat.succ_le_succ hk)⟩

lemma clock_apply (i : I) (x : D) :
    (T.clock L).time i x = clockBump (exp (T.collar.val i) * L x) := rfl

omit [NormedSpace ℝ D] in
lemma normalized (i : I) : exp (T.collar.val i) * T.spanAt i = 1 := by
  rw [spanAt,← exp_add,add_neg_cancel,exp_zero]

omit [NormedSpace ℝ P] in
lemma initial_bound (hl : ‖L‖ ≤ 1) {i : I} {z : D × P} (hz : z ∈ T.strip P i) :
    |exp (T.collar.val i) * L z.1| ≤ 1/4 := by
  rw [abs_mul,abs_of_pos (exp_pos _),← Real.norm_eq_abs]
  have h₀ : ‖z.1‖ ≤ T.spanAt i/4 := (show ‖z.1‖ ≤ T.spacing i/4 from hz).trans
    (div_le_div_of_nonneg_right (T.distance_span i) (by norm_num))
  apply (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hl).trans h₀)) (exp_pos _).le).trans
  rw [← mul_div_assoc,normalized]

omit [NormedSpace ℝ P] in
lemma clock_start (hl : ‖L‖ ≤ 1) {i : I} {z : D × P} (hz : z ∈ T.strip P i) :
    (T.clock L).time i z.1 = 0 := by
  rw [clock_apply]
  apply clockBump.zero_of_le_dist
  rw [Real.dist_eq]
  change (1:ℝ)/2 ≤ _
  exact le_trans (by linarith [(abs_le.mp (T.initial_bound L hl hz)).2] :
    (1:ℝ)/2 ≤ -(exp (T.collar.val i) * L z.1 - 1)) (neg_le_abs _)

omit [NormedSpace ℝ P] in
lemma clock_finish (hl : ‖L‖ ≤ 1) (he : L T.dir = 1) {i : I} {z : D × P}
    (hz : z ∈ T.strip P i) : (T.clock L).time i (T.offset P i z).1 = 1 := by
  rw [clock_apply]
  apply clockBump.one_of_mem_closedBall
  rw [mem_closedBall,Real.dist_eq]
  change |exp (T.collar.val i) * L (z.1 + ((T.count i:ℝ) * T.spacing i) • T.dir) - 1| ≤ 1/4
  rw [T.finish,map_add,map_smul,he,smul_eq_mul,mul_one,mul_add,normalized,add_sub_cancel_right]
  exact T.initial_bound L hl hz

theorem along (h : Passive a u) (hl : ‖L‖ ≤ 1) (he : L T.dir = 1) :
    Along T (h.endpoint D) (h.frame (T.clock L)) where
  source := ⟨(h.motion D).cost.raise (fun i => (b.positive i).le) T.weight,
    fun w => ⟨w,le_rfl,h.boxes (atEnd a D) w⟩⟩
  cost := h.cost _ T.collar.nonneg T.collar.faster.eventually_le
  adapt := ⟨_,le_rfl,h.boxes _ _⟩
  initial := by
    refine Eventually.of_forall (fun i z hz => ?_)
    rw [Passive.frame_apply,T.clock_start L hl hz,h.start]
    rfl
  terminal := by
    refine Eventually.of_forall (fun i z hz => ?_)
    rw [Passive.frame_apply,T.clock_finish L hl he hz]
    change (_,u i 1 (z.2 + 0)) = (_,u i 1 z.2 + 0)
    rw [add_zero,add_zero]
    rfl

end Track

namespace Passive

variable (h : Passive a u) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [Nontrivial D]

theorem transportable : Transportable a (h.endpoint D) := by
  obtain ⟨v,hv⟩ := unit_direction D
  obtain ⟨L,hl,he⟩ := exists_dual_vector'' ℝ v
  intro b V
  let T : Track a b D := ⟨V,v,hv⟩
  exact ⟨T,_,rfl,T.along L h hl (by simpa [T,hv] using he)⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

theorem invariance (hp : 0 < p) (low : ∀ b : Weight I, Vanishes (tails b D P) p)
    (z : ReducedH (tails a D P) p) : rmap (h.motion D).induce p z = z :=
  transport (h.motion D) (h.transportable D) hp low z

theorem invariance_two (z : ReducedH (tails a D P) 2) :
    rmap (h.motion D).induce 2 z = z := transport_two _ (h.transportable D) z

end Passive
end HaefligerThurston.ThinArray.Internal
