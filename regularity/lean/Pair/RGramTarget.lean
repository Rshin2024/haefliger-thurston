import Pair.MxInterface
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The finite-band Gram target is an empirical average of one continuous
function of the mark and sampled frequency. The amplitude factor is included in that function. -/
noncomputable section
namespace HTPair.R
open MeasureTheory Metric Filter
open scoped Topology

variable {d : Shape} {G : Type} [Group G] {a : G →* Maps d}
    {x : E d} {r β amp L R : ℝ} (W : WAnalytic x r β amp L)
    (P : Marked d G a W.N W.G R)

/-- Both test functions are evaluated at the same sampled frequency. -/
theorem gram_target (i j : Fin d.p) (g h : G) (V U : C(P.Y × Freq d,ℝ)) :
    Tendsto (fun m => (W.G m).target i j (a g m) (a h m)
      (fun k z q => V (P.marks m k z,q)) (fun k z q => U (P.marks m k z,q)))
      (hyperfilter ℕ).toFilter (𝓝 (if i = j then
        ∫ y, amp^2/(2*(d.p:ℝ)) * (P.B g y.1)^2 * P.E g h y.1 * V y * U y ∂P.μ.prod (law d) else 0)) := by
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    let F : C(P.Y × Freq d,ℝ) :=
      ⟨fun y => amp^2/(2*(d.p:ℝ)) * (P.B g y.1)^2 * P.E g h y.1 * V y * U y,
        (((continuous_const.mul (((P.B g).continuous.comp continuous_fst).pow 2)).mul
          ((P.E g h).continuous.comp continuous_fst)).mul V.continuous).mul U.continuous⟩
    apply (P.weak_prod F).congr
    intro m
    rw [Grid.target, ite_eq_left hij, (W.data m).amp]
    unfold avg
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have off : ∀ z ∉ closedBall (0 : E d) R,
        (W.G m).total (a g m z) ^ 2 * near (W.N m) k.val (a g m z) (a h m z) *
          (∫ q, V (P.marks m k.val z,q) * U (P.marks m k.val z,q) ∂law d) = 0 := by
      intro z hz
      simp [P.B_support g m z hz]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
    simp only [F, ContinuousMap.coe_mk, P.B_marks, P.E_marks, mul_assoc, integral_const_mul]
  · simp only [Grid.target, ite_eq_right hij]
    exact tendsto_const_nhds

end HTPair.R
