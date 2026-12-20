import Pair.BBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cup of two square-summable permutation cocycles, with its witness values. -/
noncomputable section
namespace HTPair.B.Test

variable {G : Type} [Group G] {F : Fin 2 → G} {flatG : G → Prop} (T : Test F flatG)

/-- Real pairing after applying the right action of the second letter. -/
def cup (g h : G) : ℝ := ∑' u, T.W g 0 (T.act h u) * T.W h 1 u

theorem cup_summable (g h : G) :
    Summable (fun u => T.W g 0 (T.act h u) * T.W h 1 u) := by
  have hs : Summable (fun u => (T.W g 0 (T.act h u))^2) :=
    (T.act h).summable_iff.mpr (T.sq g 0)
  refine Summable.of_norm_bounded (hs.add (T.sq h 1)) ?_
  intro u
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (T.W g 0 (T.act h u) - T.W h 1 u),
    sq_nonneg (T.W g 0 (T.act h u) + T.W h 1 u)]

/-- The two merged faces cancel against the end faces after reindexing the last sum. -/
theorem cup_rule (g h k : G) :
    T.cup h k - T.cup (g*h) k + T.cup g (h*k) - T.cup g h = 0 := by
  have hs (a b : G) : HasSum (fun u => T.W a 0 (T.act b u) * T.W b 1 u) (T.cup a b) :=
    (T.cup_summable a b).hasSum
  have ht := (T.act k).hasSum_iff.mpr (hs g h)
  have eq := (((hs h k).sub (hs (g*h) k)).add (hs g (h*k))).sub ht
  have hp (u : T.Q) :
      T.W h 0 (T.act k u) * T.W k 1 u -
        T.W (g*h) 0 (T.act k u) * T.W k 1 u +
        T.W g 0 (T.act (h*k) u) * T.W (h*k) 1 u -
        T.W g 0 (T.act h (T.act k u)) * T.W h 1 (T.act k u) = 0 := by
    rw [T.law, T.law, map_mul, Equiv.Perm.mul_apply]
    ring
  simpa only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, hp, tsum_zero] using
    eq.tsum_eq.symm

theorem cup_hit (hc : ∀ i j, F i * F j = F j * F i) :
    0 < T.cup (F 0) (F 1) := by
  have fix (u : T.Q) : T.W (F 0) 0 (T.act (F 1) u) = T.W (F 0) 0 u := by
    have hw := T.law (F 0) (F 1) 0 u
    rw [hc 0 1, T.law, T.miss 1 0 one_ne_zero, T.miss 1 0 one_ne_zero, add_zero,
      zero_add] at hw
    exact hw.symm
  have eq : T.cup (F 0) (F 1) = ∑' u, (T.W (F 0) 0 u)^2 := by
    apply tsum_congr
    intro u
    rw [fix, ← T.equal, pow_two]
  rw [eq]
  obtain ⟨u,hu⟩ := T.pos
  exact (pow_pos hu 2).trans_le ((T.sq (F 0) 0).le_tsum u (fun _ _ => sq_nonneg _))

theorem cup_miss : T.cup (F 1) (F 0) = 0 := by
  simp only [cup, T.miss 1 0 one_ne_zero, zero_mul, tsum_zero]

theorem cup_zero (g h : G) (hz : flatG g ∨ flatG h) : T.cup g h = 0 := by
  rcases hz with hg | hh
  · simp only [cup, T.zero g hg, zero_mul, tsum_zero]
  · simp only [cup, T.zero h hh, mul_zero, tsum_zero]

end HTPair.B.Test
