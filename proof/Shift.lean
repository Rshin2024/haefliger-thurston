import ShiftCore
import SlotAction

/-!
# Two commuting compactly supported shifts on ℝ²

The normalization is as in the manuscript. Both shifts admit smooth
compactly supported isotopies. On the positive unit square the iterates
are rational and translate reciprocal coordinates by multiples of ε.
-/

noncomputable section
namespace HaefligerThurston.Shifts
open Filter Topology Set Metric
open HaefligerThurston.Rapid HaefligerThurston.Slots
open scoped ContDiff

abbrev Plane := ℝ × ℝ

def cut (t y : ℝ) := Real.smoothTransition t * χ y
lemma cut_range (t y : ℝ) : cut t y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) χ.nonneg,
    (mul_le_of_le_one_left χ.nonneg (Real.smoothTransition.le_one _)).trans χ.le_one⟩
lemma cut_smooth (t : ℝ) : ContDiff ℝ ∞ (cut t) := contDiff_const.mul χ.contDiff

lemma cut_ψ (t s x y : ℝ) : cut t (ψ (cut s x) y) = cut t y := by
  exact congrArg (fun u => Real.smoothTransition t * u) (χ_ψ (cut_range s x) y)

lemma skew_inside (t : ℝ) : Inside (skewEquiv (cut t) (cut_range t)) 3 := by
  rintro ⟨x,y⟩ h
  change (ψ (cut t y) x,y) = (x,y)
  rw [Prod.norm_def] at h
  rcases lt_max_iff.mp h with h|h
  · have hx : 3 < |x| := by simpa [Real.norm_eq_abs] using h
    rw [ψ_out _ (by linarith : 2 ≤ |x|)]
  · have hy : 3 < |y| := by simpa [Real.norm_eq_abs] using h
    rw [cut,χ_zero hy.le,mul_zero,ψ_zero]

def Rpath (t : ℝ) : Diff Plane :=
  ⟨skewEquiv (cut t) (cut_range t),
    skew_smooth (cut_smooth t) (cut_range t),
    skew_inverse_smooth (cut_smooth t) (cut_range t),
    3,skew_inside t⟩

lemma Rpath_smul (t : ℝ) (p : Plane) :
    Rpath t • p = (ψ (cut t p.2) p.1, p.2) := rfl

lemma smooth_swap : ContDiff ℝ ∞ (Prod.swap : Plane → Plane) :=
  contDiff_snd.prodMk contDiff_fst

def Tpath (t : ℝ) : Diff Plane := by
  let s := Equiv.prodComm ℝ ℝ
  refine ⟨s.trans ((Rpath t).val.trans s),
    smooth_swap.comp ((smooth (Rpath t)).comp smooth_swap),
    smooth_swap.comp ((smooth (Rpath t)⁻¹).comp smooth_swap), 3, ?_⟩
  intro p hp
  have hs : 3 < ‖p.swap‖ := by
    simpa only [Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm] using hp
  change ((skewEquiv (cut t) (cut_range t)) p.swap).swap = p
  rw [skew_inside t p.swap hs, Prod.swap_swap]

lemma Tpath_smul (t : ℝ) (p : Plane) :
    Tpath t • p = (p.1, ψ (cut t p.1) p.2) := rfl

lemma Rpath_zero : Rpath 0 = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Plane)
  intro p
  rw [Rpath_smul, cut, Real.smoothTransition.zero, zero_mul, ψ_zero, one_smul]

lemma Tpath_zero : Tpath 0 = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Plane)
  intro p
  rw [Tpath_smul, cut, Real.smoothTransition.zero, zero_mul, ψ_zero, one_smul]

lemma commute_path (s t : ℝ) : Commute (Rpath s) (Tpath t) := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Plane)
  intro p
  rw [mul_smul,mul_smul,Rpath_smul,Tpath_smul,Tpath_smul,Rpath_smul]
  simp only [cut_ψ]

def R := Rpath 1
def T := Tpath 1

lemma R_smul (p : Plane) : R • p = (ψ (χ p.2) p.1, p.2) := by
  rw [R, Rpath_smul, cut, Real.smoothTransition.one, one_mul]

lemma T_smul (p : Plane) : T • p = (p.1, ψ (χ p.1) p.2) := by
  rw [T, Tpath_smul, cut, Real.smoothTransition.one, one_mul]

theorem commute : Commute R T := commute_path 1 1

def layout (D : Set Plane) (J : Diff Plane) : Layout (Diff Plane) Plane where
  region := D
  J := J
  R := R
  T := T
  commute := commute


/-! ## Active rectangle and closed window -/

def a : ℝ := (2 + ε/2)⁻¹
def b : ℝ := 1/2
lemma a_pos : 0 < a := by have := ε_pos; unfold a; positivity
lemma a_lt_b : a < b := by
  rw [a,b, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [ε_pos])
lemma b_lt_one : b < 1 := by norm_num [b]
lemma width : a⁻¹ - b⁻¹ < ε := by
  rw [a,b,inv_inv]
  norm_num
  linarith [ε_pos]

def rect : Set Plane := Ioo a b ×ˢ Ioo a b
def window : Set Plane := Icc a b ×ˢ Icc a b
def active : Set Plane := Ioo 0 1 ×ˢ Ioo 0 1

lemma rect_open : IsOpen rect := isOpen_Ioo.prod isOpen_Ioo
lemma window_compact : IsCompact window := isCompact_Icc.prod isCompact_Icc
lemma active_open : IsOpen active := isOpen_Ioo.prod isOpen_Ioo
lemma rect_window : rect ⊆ window := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
lemma window_interval : Icc a b ⊆ Ioo (0:ℝ) 1 := by
  intro x hx
  exact ⟨a_pos.trans_le hx.1, hx.2.trans_lt b_lt_one⟩
lemma window_active : window ⊆ active := prod_mono window_interval window_interval
lemma rect_active : rect ⊆ active := rect_window.trans window_active

/-! ## Translation in the reciprocal coordinate -/

/-- The rational formula, used only where its denominator is nonzero. -/
def rat (d x : ℝ) := x / (1 + d*x)
def advance (r : ℕ) := rat (r * ε)
def retreat (r : ℕ) := rat (-(r * ε))

lemma scale_nonneg (r : ℕ) : 0 ≤ (r:ℝ)*ε := mul_nonneg (Nat.cast_nonneg r) ε_pos.le
lemma denom_one (r : ℕ) {x : ℝ} (hx : 0 < x) : 1 ≤ 1 + (r:ℝ)*ε*x :=
  le_add_of_nonneg_right (mul_nonneg (scale_nonneg r) hx.le)
lemma denom_pos (r : ℕ) {x : ℝ} (hx : 0 < x) : 0 < 1 + (r:ℝ)*ε*x :=
  zero_lt_one.trans_le (denom_one r hx)
lemma advance_interval (r : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    advance r x ∈ Ioo (0:ℝ) 1 := by
  exact ⟨div_pos hx.1 (denom_pos r hx.1),
    (div_lt_one (denom_pos r hx.1)).mpr (hx.2.trans_le (denom_one r hx.1))⟩

lemma advance_inv (r : ℕ) {x : ℝ} (hx : 0 < x) :
    (advance r x)⁻¹ = x⁻¹ + (r:ℝ)*ε := by
  rw [advance,rat,inv_div]
  field_simp

lemma retreat_denom (r : ℕ) {x : ℝ} (hx : 0 < x) :
    1 + -((r:ℝ)*ε)*advance r x = (1 + (r:ℝ)*ε*x)⁻¹ := by
  have := denom_pos r hx
  rw [advance,rat]
  field_simp
  ring

lemma retreat_advance (r : ℕ) {x : ℝ} (hx : 0 < x) :
    retreat r (advance r x) = x := by
  have := denom_pos r hx
  rw [retreat,rat,retreat_denom r hx,advance,rat,div_inv_eq_mul,div_mul_cancel₀ _ this.ne']

lemma advance_succ (r : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    rat ε (advance r x) = advance (r+1) x := by
  have he : rat ε = advance 1 := by simp [advance]
  apply inv_injective
  rw [he,advance_inv 1 (advance_interval r hx).1, advance_inv r hx.1,
    advance_inv _ hx.1, Nat.cast_add,Nat.cast_one]
  ring

lemma ψ_active {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    ψ (χ y) x = rat ε x := by
  have hx' : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
  have hy' : |y| ≤ 2 := by rw [abs_of_pos hy.1]; linarith [hy.2]
  rw [ψ,χ_one hy',f_one hx',mul_one,mul_one,rat]

lemma R_pow_smul (r : ℕ) {p : Plane} (hp : p ∈ active) :
    R^r • p = (advance r p.1, p.2) := by
  induction r with
  | zero => simp [advance,rat]
  | succ r ih =>
    rw [pow_succ',mul_smul,ih,R_smul]
    exact Prod.ext ((ψ_active (advance_interval r hp.1) hp.2).trans (advance_succ r hp.1)) rfl

lemma T_pow_smul (j : ℕ) {p : Plane} (hp : p ∈ active) :
    T^j • p = (p.1, advance j p.2) := by
  induction j with
  | zero => simp [advance,rat]
  | succ j ih =>
    rw [pow_succ',mul_smul,ih,T_smul]
    exact Prod.ext rfl ((ψ_active (advance_interval j hp.2) hp.1).trans (advance_succ j hp.2))

def shift (i : Index) : Diff Plane := R ^ i.1 * T ^ i.2
def forward (i : Index) (p : Plane) := (advance i.1 p.1, advance i.2 p.2)
def backward (i : Index) (p : Plane) := (retreat i.1 p.1, retreat i.2 p.2)

lemma shift_smul (i : Index) {p : Plane} (hp : p ∈ active) :
    shift i • p = forward i p := by
  have h : (p.1, advance i.2 p.2) ∈ active := ⟨hp.1,advance_interval i.2 hp.2⟩
  rw [shift,mul_smul,T_pow_smul i.2 hp,R_pow_smul i.1 h]
  rfl

lemma forward_active (i : Index) : MapsTo (forward i) active active :=
  fun _ hp => ⟨advance_interval i.1 hp.1, advance_interval i.2 hp.2⟩

lemma backward_forward (i : Index) {p : Plane} (hp : p ∈ active) :
    backward i (forward i p) = p :=
  Prod.ext (retreat_advance i.1 hp.1.1) (retreat_advance i.2 hp.2.1)

lemma shift_inv_smul (i : Index) {p : Plane} (hp : p ∈ active) :
    (shift i)⁻¹ • (shift i • p) = backward i (shift i • p) := by
  rw [inv_smul_smul,shift_smul i hp,backward_forward i hp]

lemma shift_local (i : Index) {p : Plane} (hp : p ∈ active) :
    act (shift i) =ᶠ[𝓝 p] forward i :=
  (active_open.eventually_mem hp).mono (fun _ h => shift_smul i h)

lemma shift_inv_local (i : Index) {p : Plane} (hp : p ∈ active) :
    act (shift i)⁻¹ =ᶠ[𝓝 (shift i • p)] backward i := by
  have h := (smooth (shift i)⁻¹).continuous.continuousAt
    (x := shift i • p)
  have hp' : act (shift i)⁻¹ (shift i • p) ∈ active := by
    rw [act,inv_smul_smul]; exact hp
  filter_upwards [h.preimage_mem_nhds (active_open.mem_nhds hp')] with q hq
  have e := shift_inv_smul i (show (shift i)⁻¹ • q ∈ active from hq)
  rw [smul_inv_smul] at e
  exact e


/-! ## Pairwise disjoint translates, including the closed edges -/

lemma separated {r s : ℕ} (hrs : r < s) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (advance r x)⁻¹ < (advance s y)⁻¹ := by
  have hx' : 0 < x := a_pos.trans_le hx.1
  have hy' : 0 < y := a_pos.trans_le hy.1
  have h₁ := (inv_le_inv₀ hx' a_pos).mpr hx.1
  have h₂ := (inv_le_inv₀ (a_pos.trans a_lt_b) hy').mpr hy.2
  have h₃ : (r:ℝ) + 1 ≤ s := by exact_mod_cast Nat.succ_le_of_lt hrs
  rw [advance_inv r hx',advance_inv s hy']
  linarith [width,mul_le_mul_of_nonneg_right h₃ ε_pos.le]

lemma advance_index {r s : ℕ} {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (h : advance r x = advance s y) : r = s := by
  rcases lt_trichotomy r s with hlt|heq|hgt
  · exact ((separated hlt hx hy).ne (congrArg Inv.inv h)).elim
  · exact heq
  · exact ((separated hgt hy hx).ne (congrArg Inv.inv h.symm)).elim

lemma forward_index {i j : Index} {p q : Plane} (hp : p ∈ window) (hq : q ∈ window)
    (h : forward i p = forward j q) : i = j :=
  Prod.ext (advance_index hp.1 hq.1 (congrArg Prod.fst h))
    (advance_index hp.2 hq.2 (congrArg Prod.snd h))

lemma shift_index {i j : Index} {p q : Plane} (hp : p ∈ window) (hq : q ∈ window)
    (h : shift i • p = shift j • q) : i = j := by
  rw [shift_smul i (window_active hp),shift_smul j (window_active hq)] at h
  exact forward_index hp hq h

def slot (D : Set Plane) (J : Diff Plane) (i : Index) :=
  act ((layout D J).H i) '' D

variable {D : Set Plane} {J : Diff Plane}

lemma chart_eq (D : Set Plane) (J : Diff Plane) (i : Index) :
    (layout D J).H i = shift i * J := rfl

lemma chart_smul (h : MapsTo (act J) D active) (i : Index) {p : Plane} (hp : p ∈ D) :
    (layout D J).H i • p = forward i (J • p) := by
  rw [chart_eq,mul_smul,shift_smul i (show J • p ∈ active from h hp)]

lemma chart_inv_smul (h : MapsTo (act J) D active) (i : Index) {q : Plane}
    (hq : q ∈ slot D J i) :
    ((layout D J).H i)⁻¹ • q = J⁻¹ • backward i q := by
  obtain ⟨p,hp,rfl⟩ := hq
  change ((layout D J).H i)⁻¹ • ((layout D J).H i • p) = J⁻¹ • backward i ((layout D J).H i • p)
  rw [inv_smul_smul,chart_smul h i hp,backward_forward i (show J • p ∈ active from h hp),
    inv_smul_smul]

lemma slot_active (h : MapsTo (act J) D active) (i : Index) : slot D J i ⊆ active := by
  rintro q ⟨p,hp,rfl⟩
  change (layout D J).H i • p ∈ active
  rw [chart_smul h i hp]
  exact forward_active i (h hp)

lemma slot_compact (h : IsCompact D) (J : Diff Plane) (i : Index) :
    IsCompact (slot D J i) := h.image (smooth ((layout D J).H i)).continuous

lemma chart_unique (h : MapsTo (act J) D window) {i j : Index} {p q : Plane}
    (hp : p ∈ D) (hq : q ∈ D) (e : (layout D J).H i • p = (layout D J).H j • q) :
    i = j ∧ p = q := by
  have hij : i = j := by
    rw [chart_eq,chart_eq,mul_smul,mul_smul] at e
    exact shift_index (h hp) (h hq) e
  subst j
  exact ⟨rfl,MulAction.injective _ e⟩

theorem slot_disjoint (h : MapsTo (act J) D window) :
    Pairwise (fun i j => Disjoint (slot D J i) (slot D J j)) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
  exact hij (chart_unique h hp hq e.symm).1

lemma slot_disjoint_rect (h : MapsTo (act J) D rect) :
    Pairwise (fun i j => Disjoint (slot D J i) (slot D J j)) :=
  slot_disjoint (h.mono_right rect_window)

end HaefligerThurston.Shifts
