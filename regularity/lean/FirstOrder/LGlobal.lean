import FirstOrder.LActorsData
import FirstOrder.LPerm

/-! A row homothety on the whole occupied ball. -/
noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter Metric

variable {n : ℕ} {K a b : ℝ}

theorem Jets.mono {f : Field n} (h : Jets f a) (e : a ≤ b) : Jets f b :=
  fun p => ⟨(h p).1.trans e,(h p).2.trans e⟩

theorem scale_le (hK : 0 < K) (h : a ≤ b/K) : K*a ≤ b :=
  (mul_comm K a).trans_le ((le_div_iff₀ hK).mp h)

theorem global_motion (H : Template n K) (hK : 0 < K) : GlobalMotion n ((1/2)/K) := by
  intro I α _ limit decay
  have h4 : (0 : ℝ) < 4 := by norm_num
  let f (i : I) := H.f 0 0 4 (α i)
  have size (i : I) : Jets (f i) (K*|α i-1|) :=
    H.bound _ _ _ _ h4 le_rfl (by norm_num)
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in cofinite, Jets (f i) ε :=
    (decay _ (div_pos he hK)).mono fun i hi => (size i).mono (scale_le hK hi)
  have off (i : I) : ∃ R : ℝ, ∀ t x, R < ‖x‖ → f i (t,x) = 0 := by
    refine ⟨4,fun t x hx => H.off _ _ _ _ h4 _ _ ?_⟩
    exact fun h => hx.not_ge (mem_closedBall_zero_iff.mp h)
  let U : Move n I := ⟨f, fun _ => H.regular _ _ _ _ h4,
    fun i => (size i).mono (scale_le hK (limit i)),small,off,fun _ => H.start _ _ _ _ h4⟩
  obtain ⟨A,hA⟩ := realize U
  refine ⟨A,fun i x hx => ?_⟩
  have he : x ∈ closedBall (0 : E n) (4/2) := by rw [show (4:ℝ)/2 = 2 by norm_num]; exact hx
  rw [Actor.toPerm, hA]
  exact (H.inner 0 0 4 (α i) h4 x he).trans (by simp)

end HTFirst.Local
