import ThinArraySlit

/-!
# Standard rectangular sheet coordinates and integer-translated cuts

The selected j-sheet is the interval (-L,L) on the j-axis. Its period
is 2L. After removing the mandatory collars of width L−1 the remaining
interval is (-1,1). Allowed backgrounds are periodic on strictly larger
collars. The lengths may vary over the slots and over the axes.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Sheet
open Filter Set Metric Real

variable {I D J P : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedAddCommGroup P]
  {a : Weight I} {t : ℝ}

abbrev E (D J P : Type) := Space D (J → ℝ) P

def step (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P] (j : J) (t : ℝ) :
    E D J P := (0,Pi.single j t,0)

def slab (D P : Type) (j : J) (L : ℝ) : Set (E D J P) := {z | |z.2.1 j| < L}

def cuts (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P] (L : I → J → ℝ) :
    I → Set (E D J P × E D J P) := fun i => {u |
      ∃ (j : J) (m k : ℤ), |u.1.2.1 j - (2*(m:ℝ)+1)*L i j| ≤ L i j - 1 ∧
        u.2 = step D P j (2*L i j*k)}

omit [Fintype J] in
lemma step_apply (x : E D J P) (j : J) (t : ℝ) :
    (x + step D P j t).2.1 j = x.2.1 j + t := by
  simp [step]

lemma norm_step (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P] (j : J) (t : ℝ) :
    ‖step D P j t‖ = |t| := by
  simp only [step,Prod.norm_def,norm_zero,Pi.norm_single,max_eq_left (abs_nonneg t),
    max_eq_right (abs_nonneg t),Real.norm_eq_abs]

lemma step_dist (x : E D J P) (j : J) (t : ℝ) :
    dist x (x + step D P j t) = |t| := by
  rw [dist_eq_norm,show x - (x + step D P j t) = -step D P j t by abel,norm_neg,norm_step]

omit [NormedAddCommGroup D] [NormedAddCommGroup P] [DecidableEq J] in
lemma coord_le (x : E D J P) (j : J) : |x.2.1 j| ≤ ‖x.2.1‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

omit [DecidableEq J] in
lemma coord_dist (x y : E D J P) (j : J) : |x.2.1 j - y.2.1 j| ≤ dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq,dist_eq_norm (E:=J → ℝ)]
  exact (show |x.2.1 j - y.2.1 j| ≤ ‖x.2.1-y.2.1‖ from coord_le (x-y) j).trans
    ((le_max_left ..).trans (le_max_right ..))

lemma away {x L : ℝ} (m : ℤ) (hl : 1 ≤ L)
    (h : |x - (2*(m:ℝ)+1)*L| ≤ L-1) : 1 ≤ |x| := by
  obtain ⟨hu,hv⟩ := abs_le.mp h
  rcases le_or_gt 0 m with hm|hm
  · have e : 0 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith [mul_nonneg e (zero_le_one.trans hl),le_abs_self x]
  · have e : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right e (zero_le_one.trans hl),neg_le_abs x]

variable {L : I → J → ℝ}

theorem guarded (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P]
    (h : ∀ i j, 1 ≤ L i j) : Guarded (cuts D P L) := by
  intro i z v he
  obtain ⟨j,m,k,hz,hv⟩ := he
  refine ⟨(away m (h i j) hz).trans (coord_le z j),?_⟩
  apply le_trans _ (coord_le _ j)
  apply away (m+k) (h i j)
  change v = _ at hv
  rw [hv,step_apply,Int.cast_add]
  convert hz using 2
  ring

omit [DecidableEq J] in
theorem selected (a : Weight I) (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P]
    (h : ∀ i j, 1 ≤ L i j) :
    Selected (band a D (J → ℝ) P) (fun j i => slab D P j (L i j)) := by
  intro w R _
  refine Eventually.of_forall (fun i z hz j => ?_)
  exact ((coord_le z j).trans ((band_zone.mp hz).2)).trans_lt ((margin_lt R).trans_le (h i j))

end HaefligerThurston.ThinArray.Sheet
