import FiniteCritical.AverageDirections
import FiniteCritical.SpectralJacobian

/-!
Real Hilbert coordinates for all derivatives through a given order.
The coordinates are finite, and norm each derivative to within a factor two.
In particular the resulting Hilbert norm controls the actual L² norm
of the top operator norm, not just a collection of weak tests.
-/
noncomputable section

namespace Critical.Average
open FiniteOrderTools.Rapid
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r n : ℕ} {f v : E → E}

abbrev Index (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) :=
  Σ n : Fin (r+1), ↥(Probe.finite_probes E n.val).choose

def coord (j : Index E r) (f : E → E) : E → ℝ := j.2.val.value f

theorem coord_le (j : Index E r) {a : ℝ} (hf : Size f r a)
    (x : E) : ‖coord j f x‖ ≤ a :=
  j.2.val.value_le hf (Nat.le_of_lt_succ j.1.isLt) x

theorem coord_off (j : Index E r) {K : Set E} (hK : IsClosed K)
    (hs : ∀ x ∉ K, f x = 0) (x : E) (hx : x ∉ K) : coord j f x = 0 :=
  j.2.val.vanish hK hs x hx

def energy (r : ℕ) (f : E → E) (x : E) : ℝ :=
  ∑ j : Index E r, coord j f x ^ 2

theorem energy_nonneg (r : ℕ) (f : E → E) (x : E) : 0 ≤ energy r f x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem at_energy (r : ℕ) (f : E → E) (x : E) :
    At f r x (2 * Real.sqrt (energy r f x)) := by
  intro n hn
  let T := iteratedFDeriv ℝ n f x
  by_cases he : T = 0
  · change ‖T‖ ≤ _
    rw [he, norm_zero]
    positivity
  obtain ⟨P, hP, hp⟩ := (Probe.finite_probes E n).choose_spec T he
  let j : Index E r := ⟨⟨n, Nat.lt_succ_of_le hn⟩, ⟨P,hP⟩⟩
  have hsq : coord j f x ^ 2 ≤ energy r f x :=
    Finset.single_le_sum (f := fun i : Index E r => coord i f x ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hle := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs] at hle
  exact hp.trans (mul_le_mul_of_nonneg_left hle (by norm_num))

/-- The hypotheses needed for the actual Bochner-space representatives. -/
structure Regular (r : ℕ) (f : E → E) : Prop where
  cd : ContDiff ℝ r f
  compact : HasCompactSupport f

namespace Regular

theorem coord_continuous (h : Regular r f) (j : Index E r) : Continuous (coord j f) :=
  j.2.val.continuous h.cd (Nat.le_of_lt_succ j.1.isLt)

theorem coord_compact (h : Regular r f) (j : Index E r) :
    HasCompactSupport (coord j f) := by
  have hh : IsCompact (tsupport f) := h.compact
  refine HasCompactSupport.of_support_subset_isCompact hh ?_
  apply Function.support_subset_iff'.mpr
  exact coord_off j hh.isClosed (fun x hx => image_eq_zero_of_notMem_tsupport hx)

theorem energy_continuous (h : Regular r f) : Continuous (energy r f) := by
  exact continuous_finsetSum _ (fun j _ => (h.coord_continuous j).pow 2)

theorem energy_compact (h : Regular r f) : HasCompactSupport (energy r f) := by
  have hh : IsCompact (tsupport f) := h.compact
  refine HasCompactSupport.of_support_subset_isCompact hh ?_
  apply Function.support_subset_iff'.mpr
  intro x hx
  have he (j : Index E r) : coord j f x = 0 :=
    coord_off j hh.isClosed (fun _ hz => image_eq_zero_of_notMem_tsupport hz) x hx
  simp [energy, he]

omit [FiniteDimensional ℝ E] in
theorem add (h : Regular r f) (k : Regular r v) : Regular r (f+v) :=
  ⟨h.cd.add k.cd, h.compact.add k.compact⟩

omit [FiniteDimensional ℝ E] in
theorem zero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :
    Regular r (0 : E → E) := ⟨contDiff_const, HasCompactSupport.zero⟩

omit [FiniteDimensional ℝ E] in
theorem smul (h : Regular r f) (t : ℝ) : Regular r (t • f) := by
  refine ⟨contDiff_const.smul h.cd, ?_⟩
  exact h.compact.comp_left (g := fun y : E => t • y) (smul_zero _)

omit [FiniteDimensional ℝ E] in
theorem sum {ι : Type*} (s : Finset ι) {u : ι → E → E}
    (h : ∀ i, Regular r (u i)) : Regular r (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero E _
  | @insert i t hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Regular

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

abbrev Space (r : ℕ) := PiLp 2 (fun _ : Index E r => Lp ℝ 2 μ)

/-- The jet norm is the Hilbert product of actual scalar L² classes. -/
def jet (h : Regular r f) : Space μ r :=
  WithLp.toLp 2 fun j : Index E r =>
    ((h.coord_continuous j).memLp_of_hasCompactSupport (μ := μ) (p := 2)
      (h.coord_compact j)).toLp _

theorem jet_spec (h : Regular r f) (j : Index E r) :
    (jet μ h j : E → ℝ) =ᵐ[μ] coord j f :=
  ((h.coord_continuous j).memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (h.coord_compact j)).coeFn_toLp


theorem jet_congr (h : Regular r f) (k : Regular r v) (he : f = v) :
    jet μ h = jet μ k := by subst v; rfl

theorem jet_zero (r : ℕ) : jet μ (Regular.zero E r) = 0 := by
  apply PiLp.ext
  intro j
  rw [PiLp.zero_apply]
  apply Lp.ext
  filter_upwards [jet_spec μ (Regular.zero E r) j, Lp.coeFn_zero ℝ 2 μ] with x hx hz
  rw [hx, hz, coord, Probe.value]
  change j.2.val.read (iteratedFDeriv ℝ j.1.val (fun _ : E => (0 : E)) x) = 0
  rw [iteratedFDeriv_fun_zero, Pi.zero_apply, map_zero]

theorem jet_add (h : Regular r f) (k : Regular r v) :
    jet μ (h.add k) = jet μ h + jet μ k := by
  apply PiLp.ext
  intro j
  rw [PiLp.add_apply]
  apply Lp.ext
  filter_upwards [jet_spec μ (h.add k) j, jet_spec μ h j, jet_spec μ k j,
    Lp.coeFn_add (jet μ h j) (jet μ k j)] with x hx hu hv he
  have hn : j.1.val ≤ r := Nat.le_of_lt_succ j.1.isLt
  rw [hx, he, Pi.add_apply, hu, hv]
  unfold coord Probe.value
  rw [iteratedFDeriv_add (Calculus.lower h.cd hn) (Calculus.lower k.cd hn),
    Pi.add_apply, map_add]

theorem jet_smul (h : Regular r f) (t : ℝ) :
    jet μ (h.smul t) = t • jet μ h := by
  apply PiLp.ext
  intro j
  rw [PiLp.smul_apply]
  apply Lp.ext
  filter_upwards [jet_spec μ (h.smul t) j, jet_spec μ h j,
    Lp.coeFn_smul t (jet μ h j)] with x hx hu he
  have hn : j.1.val ≤ r := Nat.le_of_lt_succ j.1.isLt
  rw [hx, he, Pi.smul_apply, hu]
  unfold coord Probe.value
  rw [iteratedFDeriv_const_smul_apply (Calculus.lower h.cd hn).contDiffAt, map_smul]

theorem jet_sum {ι : Type*} (s : Finset ι) {u : ι → E → E}
    (h : ∀ i, Regular r (u i)) :
    jet μ (Regular.sum s h) = ∑ i ∈ s, jet μ (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    conv_rhs => rw [Finset.sum_empty]
    exact (jet_congr μ (Regular.sum ∅ h) (Regular.zero E r) Finset.sum_empty).trans (jet_zero μ r)
  | @insert i s hi ih =>
    conv_rhs => rw [Finset.sum_insert hi, ← ih]
    exact (jet_congr μ (Regular.sum (insert i s) h) ((h i).add (Regular.sum s h))
      (Finset.sum_insert hi)).trans (jet_add μ _ _)

theorem jet_mean {ι : Type*} [Fintype ι] (w : ι → ℝ) {u : ι → E → E}
    (h : ∀ i, Regular r (u i)) :
    jet μ (Regular.sum Finset.univ (fun i => (h i).smul (w i))) =
      ∑ i, w i • jet μ (h i) := by
  refine (jet_sum μ Finset.univ (fun i => (h i).smul (w i))).trans ?_
  exact Finset.sum_congr rfl fun i _ => jet_smul μ (h i) _

theorem jet_sq (h : Regular r f) :
    ‖jet μ h‖^2 = ∫ x, energy r f x ∂μ := by
  have hi (j : Index E r) (_ : j ∈ (Finset.univ : Finset (Index E r))) :
      Integrable (fun x => coord j f x ^ 2) μ :=
    ((h.coord_continuous j).memLp_of_hasCompactSupport (p := 2) (h.coord_compact j)).integrable_sq
  unfold energy
  rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum _ hi]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Spectral.l2_norm_square]
  apply integral_congr_ae
  filter_upwards [jet_spec μ h j] with x hx
  exact congrArg (fun s : ℝ => s^2) hx

theorem jet_dominates (h : Regular r f) (hn : n ≤ r) :
    (∫ x, ‖iteratedFDeriv ℝ n f x‖^2 ∂μ) ≤ 4 * ‖jet μ h‖^2 := by
  have hi : Integrable (fun x => ‖iteratedFDeriv ℝ n f x‖^2) μ := by
    have hc : Continuous (iteratedFDeriv ℝ n f) :=
      h.cd.continuous_iteratedFDeriv (m := n) (by exact_mod_cast hn)
    have hm := hc.memLp_of_hasCompactSupport (p := 2) (μ := μ)
      (h.compact.iteratedFDeriv (𝕜 := ℝ) n)
    exact hm.integrable_norm_pow (p := 2) (by decide)
  rw [jet_sq, ← integral_const_mul]
  refine integral_mono hi
    ((h.energy_continuous.integrable_of_hasCompactSupport h.energy_compact).const_mul 4) ?_
  intro x
  have hw := pow_le_pow_left₀ (norm_nonneg _) (at_energy r f x n hn) 2
  rw [mul_pow, Real.sq_sqrt (energy_nonneg _ _ _), show (2:ℝ)^2 = 4 by norm_num] at hw
  exact hw

theorem jet_component (h : Regular r f) (hr : 1 ≤ r) {K : Set E}
    (hK : IsClosed K) (hs : ∀ x ∉ K, f x = 0) {a b : ℝ}
    (hf : Size f r a) (hl : Size f (r-1) b) (j : Index E r) :
    Component K a b (jet μ h j) := by
  rcases j with ⟨⟨n, hn⟩, P, hP⟩
  let j : Index E r := ⟨⟨n,hn⟩,P,hP⟩
  have hz : (jet μ h j : E → ℝ) =ᵐ[μ] P.value f := jet_spec μ h j
  by_cases hlow : n ≤ r-1
  · exact .low _ hz (P.vanish hK hs) (P.value_le hf (by omega)) (P.value_le hl hlow)
  have eq : r = n := by omega
  subst r
  cases n with
  | zero => omega
  | succ n =>
    refine .top (P.tail.value f) (P.d 0) (P.hd 0) (P.tail_contDiff h.cd)
      (P.tail.vanish hK hs) ?_ ?_ (P.tail.value_le hl le_rfl)
    · exact hz.trans (Filter.Eventually.of_forall (P.value_deriv h.cd))
    · intro x
      rw [← P.value_deriv h.cd]
      exact P.value_le hf le_rfl x

end Critical.Average
