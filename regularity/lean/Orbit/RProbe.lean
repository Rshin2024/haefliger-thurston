import Orbit.MxInterface
import Orbit.REmpDefs

/-! The scalar empirical probes, with one continuous test on the marked
space. The mark is evaluated at the original point and the frequency
band of each summand. -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G : Type} [Group G] {a : G →* Maps d}
    {x : E d} {r β amp L R : ℝ} (W : WAnalytic x r β amp L)
    (P : Marked d G a W.N W.G R)

/-- Sample a continuous function of the full marked orbit on each cell. -/
def probes (i : Fin d.p) (b : G) (w : C(P.Y,ℝ)) : Weight d :=
  fun m => (W.G m).read (W.z m) i (a b m) (fun k y => w (P.marks m k y))

theorem probes_add (i : Fin d.p) (b : G) (w v : C(P.Y,ℝ)) :
    probes W P i b (w + v) = probes W P i b w + probes W P i b v := by
  funext m y
  simp only [probes, Grid.read, Pi.add_apply, ContinuousMap.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem probes_smul (i : Fin d.p) (b : G) (c : ℝ) (w : C(P.Y,ℝ)) :
    probes W P i b (c • w) = c • probes W P i b w := by
  funext m y
  simp only [probes, Grid.read, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem probes_regular (ha : ∀ b, uniformD (a b)) (i : Fin d.p) (b : G) (w : C(P.Y,ℝ)) :
    signal (probes W P i b w) :=
  W.regular i (a b) _ (ha b) (P.approx w)

theorem probes_weak (ha : ∀ b, uniformD (a b)) (i : Fin d.p) (b : G)
    (w : C(P.Y,ℝ)) (v : Weight d) (hv : lip v) :
    Tendsto (fun m => ∫ y, v m y * probes W P i b w m y) atTop (𝓝 0) :=
  W.weak i (a b) _ v (ha b) (P.approx w) hv

theorem probes_one (i : Fin d.p) (m : ℕ) (y : E d) :
    probes W P i 1 1 m y = (W.G m).read (W.z m) i 1 1 y := by
  rw [probes, map_one]
  rfl

theorem probes_approx (i : Fin d.p) :
    err (forms (W.f i) - (fun m y => probes W P i 1 1 m y • axis i)) := by
  simp_rw [probes_one]
  exact W.approx i

/-- A shift of the sampled point corresponds to right multiplication of
the probe label and precomposition of its continuous weight. -/
theorem probes_shift (i : Fin d.p) (b h : G) (v : C(P.Y,ℝ)) (m : ℕ) (y : E d) :
    probes W P i (b*h) (v.comp ⟨P.T h, P.T_cont h⟩) m y =
      probes W P i b v m (a h m y) := by
  simp only [probes, Grid.read, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    P.T_marks, map_mul, Pi.mul_apply, Equiv.Perm.mul_apply]

/-- The actual sampled derivative is independent of the cell band.
Any continuous function of that derivative factors out of the sum. -/
theorem probes_mul_A (i : Fin d.p) (b g : G) (v : C(P.Y,ℝ))
    (q : C(Matrix d,ℝ)) (m : ℕ) (y : E d) :
    probes W P i b (q.comp ⟨P.A g, P.A_cont g⟩ * v) m y =
      q (fderiv ℝ (a g m : E d → E d) y) * probes W P i b v m y := by
  simp only [probes, Grid.read, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, P.A_marks, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The shift and the two derivative factors hold before passing to any limit. -/
theorem probes_emp (w : World d G P.Y P.μ) (hA : w.A = P.A) (hT : w.T = P.T) :
    EmpLaw w a (probes W P) := by
  intro i b h j k v m y
  simp only [probes, Grid.read, shifted_apply, hA, hT, P.T_marks, P.A_marks, jac,
    map_mul, Pi.mul_apply, Equiv.Perm.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

end HTOrbit.R
