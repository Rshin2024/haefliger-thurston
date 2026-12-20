import FiniteDirect.Order
import FiniteDirect.FastLiftBase

/-! Average constant samples of the central parameter using the smooth germs
from the sphere cover. A coefficient forbidden at a point vanishes on an
ambient neighborhood of its coordinate. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Front.SmoothLift
open scoped Topology ContDiff
open Set Filter Hur.SphereGlue

variable {n m i : ℕ} {d : FramedCover n m (Edge i)} (b : Buffer d) {ε : ℝ}

private def patch (ε : ℝ) (y : Edge i) : Set (Edge i) :=
  {x | ‖central d y - central d x‖ < ε/2 ∧
    ∀ a, (central d y).1 a ≠ 0 → x ∈ interior (b.L a)}

private lemma opened (ε : ℝ) (y : Edge i) : IsOpen (patch b ε y) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h₁,h₂⟩
  have hu : Continuous (fun z => ‖central d y - central d z‖) :=
    (continuous_const.sub (central_cont d)).norm
  exact Filter.inter_mem (hu.continuousAt.eventually (gt_mem_nhds h₁))
    (eventually_all.mpr fun a => by
      by_cases ha : (central d y).1 a = 0
      · exact Eventually.of_forall fun _ h => (h ha).elim
      filter_upwards [isOpen_interior.mem_nhds (h₂ a ha)] with _ h
      exact fun _ => h)

private lemma patches (hε : 0 < ε) : univ ⊆ ⋃ y, patch b ε y := by
  intro x _
  refine mem_iUnion.mpr ⟨x, ?_, fun a ha => ?_⟩
  · rw [sub_self,norm_zero]
    exact half_pos hε
  apply b.room a
  apply subset_closure
  exact fun h => ha (coeff_zero d x a h)

variable {b} (P : Fast.Cover (patch b ε) n)

private def average (x : Edge i) (z : Model n) : Param n m :=
  ∑ t, P.weight t x z • central d (P.lab t)

private lemma smooth_average (x : Edge i) : ContDiff ℝ FiniteDirect.order (average P x) :=
  ContDiff.sum fun t _ =>
    (P.smooth t x).smul (g := fun _ : Model n => central d (P.lab t)) contDiff_const

private lemma average_agree (x : Edge i) :
    ∀ᶠ y in 𝓝 x, average P x =ᶠ[𝓝 (P.r y)] average P y := by
  filter_upwards [eventually_all.mpr (fun t => P.agree t x)] with y hy
  filter_upwards [eventually_all.mpr (fun t => hy t)] with z hz
  exact Finset.sum_congr rfl fun t _ => congrArg (fun u : ℝ => u • central d (P.lab t)) (hz t)

private lemma average_permit (x : Edge i) :
    ∀ᶠ z in 𝓝 (P.r x), b.Permitted x (average P x z) := by
  have hw : ∀ᶠ z in 𝓝 (P.r x), ∀ t, x ∉ patch b ε (P.lab t) → P.weight t x z = 0 := by
    apply eventually_all.mpr
    intro t
    by_cases h : x ∈ patch b ε (P.lab t)
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    filter_upwards [P.off t x h] with _ e
    exact fun _ => e
  filter_upwards [hw] with z hz
  intro a ha
  rw [average, Prod.fst_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [Prod.smul_fst,Pi.smul_apply]
  by_cases h : (central d (P.lab t)).1 a = 0
  · rw [h]
    exact smul_zero (A := Op n) (P.weight t x z)
  rw [hz t (fun k => ha (interior_subset (k.2 a h)))]
  exact zero_smul ℝ ((central d (P.lab t)).1 a)

private lemma average_close (x : Edge i) (hε : 0 < ε) :
    ‖average P x (P.r x) - central d x‖ < ε := by
  let w (t : P.κ) := P.weight t x (P.r x)
  have one : ∑ t, w t = 1 := P.total x
  have hs : average P x (P.r x) - central d x =
      ∑ t, w t • (central d (P.lab t) - central d x) := by
    have hc : (∑ t, w t • central d x) = central d x := by
      calc
        _ = (∑ t, w t) • central d x :=
          (Finset.sum_smul (s := Finset.univ) (f := w) (x := central d x)).symm
        _ = _ := by rw [one,one_smul]
    simp only [smul_sub,Finset.sum_sub_distrib,hc]
    rfl
  rw [hs]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  calc
    _ ≤ ∑ t, ‖w t • (central d (P.lab t) - central d x)‖ := norm_sum_le _ _
    _ ≤ ∑ t, w t * (ε/2) := by
      apply Finset.sum_le_sum
      intro t _
      have hn : 0 ≤ w t := P.nonneg t x
      rw [norm_smul,Real.norm_of_nonneg hn]
      by_cases h : x ∈ patch b ε (P.lab t)
      · exact mul_le_mul_of_nonneg_left h.1.le hn
      have e : w t = 0 := (P.off t x h).eq_of_nhds
      rw [e,zero_mul,zero_mul]
    _ = ε/2 := by rw [← Finset.sum_mul, one, one_mul]

theorem exists_lift (hi : i < n) (b : Buffer d) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (SmoothLift b ε) := by
  obtain ⟨P⟩ := Fast.cover hi (patch b ε) (opened b ε) (patches b hε)
  exact ⟨{ r := P.r
           inside := P.inside
           W := average P
           smooth := smooth_average P
           agree := average_agree P
           permit := average_permit P
           close := fun x => average_close P x hε }⟩

end FiniteOrderTools.FiniteGerms.Front.SmoothLift
