import Pair.MxInterface
import Pair.REmpDefs
import Pair.RDirection
import Pair.RProduct

/-! The scalar empirical probes, with one continuous test on the marked
space. The mark is evaluated at the original point and the frequency
band of each summand. The frequency coordinate is the actual tone. -/
noncomputable section
namespace HTPair.R
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G : Type} [Group G] {a : G →* Maps d}
    {x : E d} {r β amp L R : ℝ} (W : WAnalytic x r β amp L)
    (P : Marked d G a W.N W.G R)

/-- Sample a continuous function of the full marked orbit on each cell. -/
def probes (i : Fin d.p) (b : G) (w : C(P.Y × Freq d,ℝ)) : Weight d :=
  fun m => (W.G m).read (W.z m) i (a b m) (fun k y q => w (P.marks m k y, q))

theorem probes_add (i : Fin d.p) (b : G) (w v : C(P.Y × Freq d,ℝ)) :
    probes W P i b (w + v) = probes W P i b w + probes W P i b v := by
  funext m y
  simp only [probes, Grid.read, Pi.add_apply, ContinuousMap.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem probes_smul (i : Fin d.p) (b : G) (c : ℝ) (w : C(P.Y × Freq d,ℝ)) :
    probes W P i b (c • w) = c • probes W P i b w := by
  funext m y
  simp only [probes, Grid.read, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem probes_regular (ha : ∀ b, uniformD (a b)) (i : Fin d.p) (b : G) (w : C(P.Y × Freq d,ℝ)) :
    signal (probes W P i b w) :=
  W.regular i (a b) _ (ha b) (P.approx w)

theorem probes_weak (ha : ∀ b, uniformD (a b)) (i : Fin d.p) (b : G)
    (w : C(P.Y × Freq d,ℝ)) (v : Weight d) (hv : lip v) :
    Tendsto (fun m => ∫ y, v m y * probes W P i b w m y) atTop (𝓝 0) :=
  W.weak i (a b) _ v (ha b) (P.approx w) hv

theorem probes_one (i : Fin d.p) (m : ℕ) (y : E d) :
    probes W P i 1 1 m y = (W.G m).read (W.z m) i 1 1 y := by
  rw [probes, map_one]
  rfl

/-- Reading the directional profile yields the corresponding leading
coordinate of the logarithmic derivative of the witness. -/
theorem probes_direction (i : Fin d.p) (j : Ind d) (m : ℕ) (y : E d) :
    probes W P i 1 (direction d P.Y j) m y =
      (W.G m).read (W.z m) i 1 (fun _ _ q => power (unit d q) j) y := by
  rw [probes, map_one]
  rfl

theorem probes_approx (i : Fin d.p) (j : Ind d) :
    errScalar (fun m y => form (W.f i m) y j - probes W P i 1 (direction d P.Y j) m y) := by
  simp_rw [probes_direction]
  exact W.approx i j

/-- A shift of the sampled point corresponds to right multiplication of
the probe label and precomposition of its continuous weight. -/
theorem probes_shift (i : Fin d.p) (b h : G) (v : C(P.Y × Freq d,ℝ)) (m : ℕ) (y : E d) :
    probes W P i (b*h) (v.comp ⟨fun z => (P.T h z.1, z.2),
      ((P.T_cont h).comp continuous_fst).prodMk continuous_snd⟩) m y =
      probes W P i b v m (a h m y) := by
  simp only [probes, Grid.read, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    P.T_marks, map_mul, Pi.mul_apply, Equiv.Perm.mul_apply]

/-- The actual sampled derivative is independent of the cell band.
Any continuous function of that derivative factors out of the sum. -/
theorem probes_mul_A (i : Fin d.p) (b g : G) (v : C(P.Y × Freq d,ℝ))
    (q : C(Matrix d,ℝ)) (m : ℕ) (y : E d) :
    probes W P i b (q.comp ⟨P.A g ∘ (Prod.fst : P.Y × Freq d → P.Y),
      (P.A_cont g).comp continuous_fst⟩ * v) m y =
      q (fderiv ℝ (a g m : E d → E d) y) * probes W P i b v m y := by
  simp only [probes, Grid.read, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, Function.comp_apply, P.A_marks, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The Jacobian and coordinate pullback move through the finite cell
sum, leaving its terminal frequency unchanged. -/
theorem probes_emp (w : World d G P.Y P.μ) (hA : w.A = P.A) (hT : w.T = P.T) :
    EmpLaw w.prod a (probes W P) := by
  intro i b h j k v m y
  simp only [probes, Grid.read, shifted_apply, World.prod, hA, hT, P.T_marks, P.A_marks,
    jac, map_mul, Pi.mul_apply, Equiv.Perm.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

end HTPair.R
