import PlaceCoordinate

/-!
# Compatibility with the separated address strips

Use half the stated clearance for the input. A small reparametrization
of this strip, independent of the address, puts the physical chart
inside the prescribed disjoint domains. At the zero address the two
linear scales compose exactly.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Set Real Assembly.Address

variable {x q d r L D : ℝ}

def shift (L D q x : ℝ) := exp (-L) * travel (exp (-D)*q) (exp (-D)*x)

lemma shift_zero (L D x : ℝ) : shift L D 0 x = exp (-(L+D)) * x := by
  rw [shift,mul_zero,travel_zero,← mul_assoc,← exp_add,neg_add]

lemma shift_step {k : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q) (hx : |x| < 1) :
    shift L D (q+k) x =
      exp (-L) * travel (exp (-D)*k) (exp L * shift L D q x) := by
  have hs : exp (-D)*x < 1 := by
    have e := mul_le_of_le_one_left (abs_nonneg x) (exp_le_one_iff.mpr (neg_nonpos.mpr hD))
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans_lt (e.trans_lt hx)
  rw [shift,shift,← mul_assoc (exp L),← exp_add,add_neg_cancel,exp_zero,one_mul,
    travel_add hs (mul_nonneg (exp_pos _).le hq),mul_add]

def pre (d x : ℝ) := x/(1-d*x)

lemma pre_lt (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/3) (hx : |x| ≤ r/2) :
    |pre d x| < r := by
  have hb : d*x ≤ r/2 := (mul_le_mul_of_nonneg_left (le_abs_self x) hd.le).trans
    ((mul_le_of_le_one_left (abs_nonneg x) hd').trans hx)
  have hp : 1/2 < 1-d*x := by linarith
  rw [pre,abs_div,abs_of_pos (by linarith : 0 < 1-d*x),div_lt_iff₀ (by linarith)]
  linarith [mul_lt_mul_of_pos_left hp hr]

lemma channel_shift (hd : 0 < d) (hd' : d ≤ 1) (hq : 0 ≤ q)
    (hr : 0 < r) (hr' : r ≤ 1/3) (hx : |x| ≤ r/2) :
    travel (d*q) (d*x) = channel (d*(q+pre d x)) := by
  have hb : d*x ≤ r/2 := (mul_le_mul_of_nonneg_left (le_abs_self x) hd.le).trans
    ((mul_le_of_le_one_left (abs_nonneg x) hd').trans hx)
  have hp : 0 < 1-d*x := by linarith
  have hz : -1/3 ≤ d*(q+pre d x) := by
    have he := (abs_lt.mp (pre_lt hd hd' hr hr' hx)).1
    have hu := mul_le_mul_of_nonneg_left (show -1/3 ≤ q + pre d x by linarith) hd.le
    linarith
  have he : 1 + d*(q + pre d x) = (1 + d*q*(1-d*x))/(1-d*x) := by
    rw [pre,mul_add,← mul_div_assoc,eq_div_iff hp.ne',add_mul,add_mul,div_mul_cancel₀ _ hp.ne']
    ring
  have hv : d*(q+pre d x)/(1+d*(q+pre d x)) = 1-1/(1+d*(q+pre d x)) := by
    rw [eq_sub_iff_add_eq,←add_div,add_comm,div_self (by linarith)]
  rw [channel_active hz,hv,he,one_div,inv_div,travel,Shifts.rat]

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}

def compression (L D : S → ℝ) : Compression L :=
  ⟨D,channel,channel_strict.injective,channel_range⟩

def location (R : Phases a) (u : Nodes R) := Phases.pos R u.source u.val.2

def gap (a : ∀ s, Addresses (I s)) (i : All I) := radius (address a i) / 2

lemma gap_pos (a : ∀ s, Addresses (I s)) (i : All I) : 0 < gap a i := by
  exact div_pos (radius_pos _) (by norm_num)

lemma radius_cap (n : ℕ) : radius n ≤ 1/3 :=
  div_le_div_of_nonneg_right (clearance_small _) (by norm_num)

lemma gap_small (a : ∀ s, Addresses (I s)) (i : All I) : gap a i ≤ 1/6 := by
  rw [gap]
  linarith [radius_cap (address a i)]

lemma location_nn (R : Phases a) (u : Nodes R) : 0 ≤ location R u :=
  ((R _).bounded _ _ u.property).1

theorem shift_in_strip (L D : S → ℝ) (hD : ∀ s, 0 ≤ D s) (R : Phases a) (u : Nodes R)
    (hx : |x| ≤ gap a u.source) :
    shift (L (row u)) (D (row u)) (location R u) x ∈
      (compression L D).chart (row u) '' R.strip u := by
  have hd := exp_pos (-D (row u))
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (hD (row u)))
  refine ⟨location R u + pre (exp (-D (row u))) x,?_,?_⟩
  · change |_ - location R u| < radius (address a u.source)
    rw [add_sub_cancel_left]
    exact pre_lt hd he (radius_pos _) (radius_cap _) hx
  · exact congrArg (exp (-L (row u)) * ·)
      (channel_shift hd he (location_nn R u) (radius_pos _) (radius_cap _) hx).symm

end HaefligerThurston.Placement
