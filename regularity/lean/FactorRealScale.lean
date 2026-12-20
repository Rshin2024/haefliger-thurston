import FactorRealSmooth

/-!
# Uniform low-pass bounds and the three scales
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data
open scoped ContDiff

def time (δ : ℝ) := δ^7
def freq (δ : ℝ) := 1/δ^2

structure Range (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/64

namespace Range
variable {δ : ℝ} (h : Range δ)
include h

lemma one : δ ≤ 1 := h.small.trans (by norm_num)
lemma tpos : 0 < time δ := pow_pos h.pos 7
lemma tle : time δ ≤ δ := (pow_le_pow_of_le_one h.pos.le h.one
  (by decide : 1 ≤ 7)).trans_eq (pow_one _)
lemma tiny : time δ ≤ 1/64 := h.tle.trans h.small
lemma t1 : time δ ≤ 1 := h.tle.trans h.one
lemma freq_pos : 0 < freq δ := by unfold freq; have := h.pos; positivity
lemma freq_one : 1 ≤ freq δ := by
  unfold freq
  have := h.pos
  rw [le_div_iff₀ (by positivity : 0 < δ^2),one_mul]
  exact pow_le_one₀ h.pos.le h.one

omit h in
lemma lower (δ : ℝ) : 2/freq δ = 2*δ^2 := by rw [freq,one_div,div_inv_eq_mul]
omit h in
lemma radius (δ : ℝ) : 1 + 1/freq δ = 1 + δ^2 := by rw [freq,one_div_one_div]

lemma inner : 1+δ^2 ≤ 5/4 := by nlinarith [h.pos,h.small]
lemma outer : 1+δ^2+3*time δ ≤ 1+δ/8 := by
  have e : time δ ≤ δ^2 := pow_le_pow_of_le_one h.pos.le h.one (by decide)
  nlinarith [h.pos,h.small]

lemma gain : time δ * freq δ ^ 2 ≤ δ^2 := by
  have hd := h.pos
  calc
    _ = δ^3 := by unfold time freq; field_simp
    _ ≤ _ := pow_le_pow_of_le_one hd.le h.one (by decide)

lemma low {u : ℝ} (hu : u ≤ δ^16) : u ≤ time δ ^ 2 := by
  rw [time,← pow_mul]
  exact hu.trans (pow_le_pow_of_le_one h.pos.le h.one (by decide))

lemma low_div {u : ℝ} (hu : u ≤ δ^16) : u / time δ ≤ time δ := by
  rw [div_le_iff₀ h.tpos,← sq]
  exact h.low hu

end Range

variable {I : Type} [Fintype I] [DecidableEq I]
  {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s m : ℕ} {C : ℕ → ℝ} {N δ : ℝ}

namespace Smoothing

variable (p : Smoothing μ N C)

omit [μ.IsAddHaarMeasure] in
lemma summed (hc : ∀ j, 0 ≤ C j) (hn : 1 ≤ N) (h : Jet I) (r j : ℕ) :
    total μ (r+j) (p.p h) ≤
      (((r+j+1:ℕ):ℝ) * (∑ i ∈ Finset.range (j+1), C i)) * N^j * total μ r (field h) := by
  let D := ∑ i ∈ Finset.range (j+1), C i
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => hc _
  have hi (k : ℕ) (hk : k ≤ r+j) :
      orderNorm μ k (p.p h) ≤ D * N^j * total μ r (field h) := by
    let b := min k r
    have hb : b ≤ r := min_le_right _ _
    have he : k-b ≤ j := by unfold b; omega
    have hD : C (k-b) ≤ D := Finset.single_le_sum (f:=C) (fun i _ => hc i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
    have h₀ := zero_le_one.trans hn
    have ht := p.gain h b (k-b)
    rw [Nat.add_sub_of_le (min_le_left k r)] at ht
    exact ht.trans (mul_le_mul (mul_le_mul hD (pow_le_pow_right₀ hn he) (by positivity) hd)
      (order_le_total μ hb _) (order_nn ..) (by positivity))
  apply (Finset.sum_le_sum (s:=Finset.range (r+j+1))
    (fun k hk => hi k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))).trans_eq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold D
  ring

omit [μ.IsAddHaarMeasure] in
lemma inner_support (p : Smoothing μ (freq δ) C) (hd : Range δ) (h : Jet I) :
    InnerSupport (p.p h) := by
  intro x hx
  apply p.support
  rw [Range.radius]
  exact hd.inner.trans_lt hx

end Smoothing

namespace Frame
variable (F : Frame I m)

def second (i : Fin m) (f : Space I → Space I) := F.coeff i • f

omit [DecidableEq I] in
lemma second_smooth (i : Fin m) {f : Space I → Space I} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (F.second i f) := (F.smooth i).smul hf

omit [DecidableEq I] in
lemma second_zero (i : Fin m) {f : Space I → Space I} {x : Space I} (h : f x = 0) :
    F.second i f x = 0 := by change F.coeff i x • f x = 0; rw [h,smul_zero]

omit [DecidableEq I] in
lemma second_support (i : Fin m) {f : Space I → Space I} (hf : InnerSupport f) :
    InnerSupport (F.second i f) := fun x hx => F.second_zero i (hf x hx)

variable (μ)

theorem second_total [Nonempty I] (s i j : ℕ) (hc : ∀ k, 0 ≤ C k) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {δ : ℝ}, Range δ → ∀ p : Smoothing μ (freq δ) C,
      ∀ h : Jet I, ∀ l : Fin m,
      total μ (s+i+j) (F.second l (p.p h)) ≤ D * freq δ ^ j * q μ s i h := by
  choose A hA ha using fun l => cutoff_total μ (F.smooth l) (F.compact l) (s+i+j)
  obtain ⟨P,hP,hp⟩ := total_to_order μ (isCompact_closedBall (0:Space I) 1) subset_rfl (s+i)
  let B := ((s+i+j+1:ℕ):ℝ) * (∑ k ∈ Finset.range (j+1), C k)
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => hc k)
  obtain ⟨D,hD⟩ := Finite.exists_le (fun l => A l * B * P)
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro δ hd p v l
  have hl := hA l
  have hn := hd.freq_pos
  have hv : total μ (s+i) (field v) ≤ P * q μ s i v := by
    rw [q_eq]
    exact hp _ (field_smooth v) (field_unit v).support
  apply (ha l _ (p.smooth v) (p.inner_support hd v).two.compact).trans
  apply (mul_le_mul_of_nonneg_left (p.summed hc hd.freq_one v (s+i) j) hl).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (mul_nonneg hB (pow_nonneg hn.le j))) hl).trans
  calc
    _ = A l * B * P * freq δ ^ j * q μ s i v := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((hD l).trans (le_max_right _ _)) (pow_nonneg hn.le _)) (apply_nonneg _ _)

end Frame
end HaefligerThurston.Factor.Concrete
