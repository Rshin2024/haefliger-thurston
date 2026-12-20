import Orbit.ABase

/-! Uniformly supported continuous sequences and bounded Lipschitz multipliers. -/
noncomputable section
namespace HTOrbit
open Metric
open scoped NNReal ContDiff

variable {d : Shape} {u v w : Weight d} {g : Maps d}

lemma lip.continuous (hw : lip w) (n : ℕ) : Continuous (w n) := by
  obtain ⟨C, hC, _, hw⟩ := hw
  let L : ℝ≥0 := ⟨C, zero_le_one.trans hC⟩
  have h : LipschitzWith L (w n) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact hw n x y
  exact h.continuous

lemma lip.one : lip (1 : Weight d) := by
  refine ⟨1, le_rfl, ?_, ?_⟩
  · intro n x
    simp
  · intro n x y
    simp

lemma lip.add (hu : lip u) (hv : lip v) : lip (u + v) := by
  obtain ⟨A, hA, hu, lu⟩ := hu
  obtain ⟨B, hB, hv, lv⟩ := hv
  refine ⟨A + B, hA.trans (le_add_of_nonneg_right (zero_le_one.trans hB)), ?_, ?_⟩
  · intro n x
    exact (abs_add_le ..).trans (add_le_add (hu n x) (hv n x))
  · intro n x y
    change |u n x + v n x - (u n y + v n y)| ≤ _
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le ..).trans (add_le_add (lu n x y) (lv n x y))

lemma lip.mul (hu : lip u) (hv : lip v) : lip (u * v) := by
  obtain ⟨A, hA, hu, lu⟩ := hu
  obtain ⟨B, hB, hv, lv⟩ := hv
  have hA' := zero_le_one.trans hA
  have hB' := zero_le_one.trans hB
  have hAB : A * B ≤ A * B + A * B := le_add_of_nonneg_right (mul_nonneg hA' hB')
  refine ⟨A * B + A * B, (one_le_mul_of_one_le_of_one_le hA hB).trans hAB, ?_, ?_⟩
  · intro n x
    change |u n x * v n x| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hu n x) (hv n x) (abs_nonneg _) hA').trans hAB
  · intro n x y
    change |u n x * v n x - u n y * v n y| ≤ _
    rw [show u n x * v n x - u n y * v n y =
      (u n x - u n y) * v n x + u n y * (v n x - v n y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    refine (add_le_add
      (mul_le_mul (lu n x y) (hv n x) (abs_nonneg _) (mul_nonneg hA' dist_nonneg))
      (mul_le_mul (hu n y) (lv n x y) (abs_nonneg _) hA')).trans ?_
    exact le_of_eq (by ring)

private lemma dist_bound {C : ℝ} {f : D d} (hf : ctrl C f) (x y : E d) :
    dist (f x) (f y) ≤ (C + 1) * dist x y := by
  have hd := hf.1.regular.differentiable (by simp)
  let L : ℝ≥0 := ⟨C+1, add_nonneg hf.1.nonneg zero_le_one⟩
  have hp (z : E d) : ‖fderiv ℝ (f : E d → E d) z‖₊ ≤ L := by
    change ‖fderiv ℝ (f : E d → E d) z‖ ≤ C + 1
    rw [← norm_iteratedFDeriv_one]
    simpa only [pow_one] using
      Critical.Calculus.positive_jet hf.1.regular (hf.1.size z) 1 le_rfl (by omega)
  exact (lipschitzWith_of_nnnorm_fderiv_le hd hp).dist_le_mul x y

lemma lip.comp (hw : lip w) (hg : uniformD g) :
    lip (fun n x => w n (g n x)) := by
  obtain ⟨A, hA, hw, lw⟩ := hw
  obtain ⟨C, hC, hc⟩ := hg
  have hA' := zero_le_one.trans hA
  have hm : A ≤ A * (C + 1) :=
    le_mul_of_one_le_right hA' (le_add_of_nonneg_left (zero_le_one.trans hC))
  refine ⟨A * (C + 1), hA.trans hm, fun n x => (hw n (g n x)).trans hm, ?_⟩
  intro n x y
  rw [mul_assoc]
  exact (lw n (g n x) (g n y)).trans
    (mul_le_mul_of_nonneg_left (dist_bound (hc n) x y) hA')

lemma signal.zero : signal (0 : Weight d) := by
  refine ⟨fun _ => continuous_const, 1, le_rfl, ?_, fun _ _ _ => rfl⟩
  intro n x
  simp

lemma signal.add (hu : signal u) (hv : signal v) : signal (u + v) := by
  obtain ⟨cu, A, hA, hu, su⟩ := hu
  obtain ⟨cv, B, hB, hv, sv⟩ := hv
  have a : A ≤ A + B := le_add_of_nonneg_right (zero_le_one.trans hB)
  have b : B ≤ A + B := le_add_of_nonneg_left (zero_le_one.trans hA)
  refine ⟨fun n => (cu n).add (cv n), A+B, hA.trans a, ?_, ?_⟩
  · intro n x
    exact (abs_add_le ..).trans (add_le_add (hu n x) (hv n x))
  · intro n x hx
    change u n x + v n x = 0
    rw [su n x (a.trans_lt hx), sv n x (b.trans_lt hx), add_zero]

lemma signal.neg (hu : signal u) : signal (-u) := by
  obtain ⟨cu, A, hA, hu, su⟩ := hu
  refine ⟨fun n => (cu n).neg, A, hA, ?_, ?_⟩
  · intro n x
    change |-u n x| ≤ A
    rw [abs_neg]
    exact hu n x
  · intro n x hx
    change -u n x = 0
    rw [su n x hx, neg_zero]

lemma signal.sub (hu : signal u) (hv : signal v) : signal (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

lemma signal.smul (ha : signal u) (c : ℝ) : signal (c • u) := by
  obtain ⟨cu, A, hA, hu, su⟩ := ha
  refine ⟨fun n => (cu n).const_smul c, max A (|c| * A),
    hA.trans (le_max_left ..), ?_, ?_⟩
  · intro n x
    change |c * u n x| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hu n x) (abs_nonneg _)).trans (le_max_right ..)
  · intro n x hx
    change c * u n x = 0
    rw [su n x ((le_max_left ..).trans_lt hx), mul_zero]

lemma signal.mul_lip (hu : signal u) (hw : lip w) : signal (w * u) := by
  have cw := hw.continuous
  obtain ⟨cu, A, hA, hu, su⟩ := hu
  obtain ⟨B, hB, hw, _⟩ := hw
  have a : A ≤ B * A := le_mul_of_one_le_left (zero_le_one.trans hA) hB
  refine ⟨fun n => (cw n).mul (cu n), B * A, hA.trans a, ?_, ?_⟩
  · intro n x
    change |w n x * u n x| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hw n x) (hu n x) (abs_nonneg _) (zero_le_one.trans hB)
  · intro n x hx
    change w n x * u n x = 0
    rw [su n x (a.trans_lt hx), mul_zero]

lemma signal.comp (hu : signal u) (hg : uniformD g) :
    signal (fun n x => u n (g n x)) := by
  obtain ⟨cu, A, hA, hu, su⟩ := hu
  obtain ⟨C, _, hc⟩ := hg
  have a : A ≤ max A C := le_max_left ..
  refine ⟨fun n => (cu n).comp (hc n).1.regular.continuous,
    max A C, hA.trans a, fun n x => (hu n (g n x)).trans a, ?_⟩
  intro n x hx
  have he : g n x = x := (hc n).1.supp x (by
    rw [mem_closedBall_zero_iff]
    exact not_le.mpr ((le_max_right ..).trans_lt hx))
  change u n (g n x) = 0
  rw [he, su n x (a.trans_lt hx)]

variable {U V : Probe d}

lemma good.zero : good (0 : Probe d) := by
  refine ⟨fun _ => continuous_const, 1, le_rfl, ?_, fun _ _ _ => rfl⟩
  intro n x
  change ‖(0 : Tensor d)‖ ≤ 1
  simp

lemma good.add (h : good U) (k : good V) : good (U + V) := by
  obtain ⟨cu, A, hA, hu, su⟩ := h
  obtain ⟨cv, B, hB, hv, sv⟩ := k
  have a : A ≤ A + B := le_add_of_nonneg_right (zero_le_one.trans hB)
  have b : B ≤ A + B := le_add_of_nonneg_left (zero_le_one.trans hA)
  refine ⟨fun n => (cu n).add (cv n), A+B, hA.trans a, ?_, ?_⟩
  · intro n x
    exact (norm_add_le ..).trans (add_le_add (hu n x) (hv n x))
  · intro n x hx
    change U n x + V n x = 0
    rw [su n x (a.trans_lt hx), sv n x (b.trans_lt hx), add_zero]

lemma good.neg (h : good U) : good (-U) := by
  obtain ⟨cu, A, hA, hu, su⟩ := h
  refine ⟨fun n => (cu n).neg, A, hA, ?_, ?_⟩
  · intro n x
    change ‖-U n x‖ ≤ A
    rw [norm_neg]
    exact hu n x
  · intro n x hx
    change -U n x = 0
    rw [su n x hx, neg_zero]

lemma good.sub (h : good U) (k : good V) : good (U - V) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma good.smul (h : good U) (c : ℝ) : good (c • U) := by
  obtain ⟨cu, A, hA, hu, su⟩ := h
  refine ⟨fun n => (cu n).const_smul c, max A (|c| * A),
    hA.trans (le_max_left ..), ?_, ?_⟩
  · intro n x
    change ‖c • U n x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hu n x) (abs_nonneg _)).trans (le_max_right ..)
  · intro n x hx
    change c • U n x = 0
    rw [su n x ((le_max_left ..).trans_lt hx), smul_zero]

lemma good.comp (h : good U) (j : Ind d) : signal (A.comp U j) := by
  obtain ⟨cu, C, hC, hu, su⟩ := h
  refine ⟨fun n => (continuous_apply j).comp (cu n), C, hC, ?_, ?_⟩
  · intro n x
    change |U n x j| ≤ C
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (U n x) j).trans (hu n x)
  · intro n x hx
    change U n x j = 0
    rw [su n x hx]
    rfl

lemma good.weigh (h : good U) (hw : lip w) : good (A.weigh w U) := by
  have cw := hw.continuous
  obtain ⟨cu, C, hC, hu, su⟩ := h
  obtain ⟨B, hB, hw, _⟩ := hw
  have a : C ≤ B * C := le_mul_of_one_le_left (zero_le_one.trans hC) hB
  refine ⟨fun n => (cw n).smul (cu n), B * C, hC.trans a, ?_, ?_⟩
  · intro n x
    change ‖w n x • U n x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hw n x) (hu n x) (norm_nonneg _) (zero_le_one.trans hB)
  · intro n x hx
    change w n x • U n x = 0
    rw [su n x (a.trans_lt hx), smul_zero]

def goodSpace (d : Shape) : Submodule ℝ (Probe d) where
  carrier := {U | good U}
  zero_mem' := good.zero
  add_mem' := fun hu hv => good.add hu hv
  smul_mem' := fun c _ hu => good.smul hu c

end HTOrbit
