import FactorRealPlan

/-!
# The actual first and second entries of the low-frequency word

The first entry has displacement δ⁷ times a fixed field. The second
entry has displacement δ⁻⁷ times a cutoff multiple of the canonical
low pass. The supported group elements are formed by small perturbations.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s m : ℕ} {F : Frame I m} {δ : ℝ} {h : Jet I}

omit [DecidableEq I] in
lemma rep_move [Nonempty I] {f : Space I → Space I} (hf : ContDiff ℝ ∞ f) (hk : WithinTwo f)
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ 1/2) : displacement (rep f) = f := by
  obtain ⟨A,hA⟩ := disk_exists hf hk hd
  have he : rep f = A := rep_eq A (fun x => by rw [← hA,← smul_eq])
  rw [he,hA]

omit [DecidableEq I] in
lemma within_scale {f : Space I → Space I} (h : WithinTwo f) (t : ℝ) : WithinTwo (t • f) :=
  fun x hx => by rw [Pi.smul_apply,h x hx,smul_zero]

namespace Frame
variable (F : Frame I m)

def leftField (δ : ℝ) (l : Fin m) := time δ • (F.motion l).first
def rightField (δ : ℝ) (f : Space I → Space I) (l : Fin m) :=
  (time δ)⁻¹ • F.second l f

def left (δ : ℝ) (l : Fin m) := rep (F.leftField δ l)
def right (δ : ℝ) (f : Space I → Space I) (l : Fin m) := rep (F.rightField δ f l)
def cell (δ : ℝ) (f : Space I → Space I) (l : Fin m) := (F.left δ l,F.right δ f l)
def list (δ : ℝ) (f : Space I → Space I) := List.ofFn (F.cell δ f)

omit [DecidableEq I] in
lemma left_smooth (δ : ℝ) (l : Fin m) : ContDiff ℝ ∞ (F.leftField δ l) :=
  (F.motion l).first_smooth.const_smul (time δ)

omit [DecidableEq I] in
lemma left_support (δ : ℝ) (l : Fin m) : WithinTwo (F.leftField δ l) :=
  within_scale (F.motion l).first_support _

omit [DecidableEq I] in
lemma right_smooth (δ : ℝ) {f : Space I → Space I} (hf : ContDiff ℝ ∞ f) (l : Fin m) :
    ContDiff ℝ ∞ (F.rightField δ f l) :=
  (F.second_smooth l hf).const_smul (time δ)⁻¹

omit [DecidableEq I] in
lemma right_support (δ : ℝ) {f : Space I → Space I} (hs : InnerSupport f) (l : Fin m) :
    WithinTwo (F.rightField δ f l) :=
  within_scale (F.second_support l hs).two _

omit [DecidableEq I] in
lemma list_first (δ : ℝ) (f : Space I → Space I) :
    (F.list δ f).map Prod.fst = List.ofFn (F.left δ) := by
  rw [list,List.map_ofFn]
  rfl

end Frame

namespace Plan.Small
variable {z : Plan μ F s} (H : z.Small δ) (p : Smoothing μ (freq δ) z.C)
include H

lemma left_total (i : ℕ) (l : Fin m) {k : ℕ} (hk : k ≤ s+i+1) :
    total μ k (F.leftField δ l) ≤ z.D i * time δ := by
  rw [Frame.leftField,total_scale μ (F.motion l).first_smooth H.tpos.le,mul_comm (z.D i)]
  exact mul_le_mul_of_nonneg_left ((total_mono μ hk _).trans (z.first i l)) H.tpos.le

lemma right_total (h : Jet I) (i : ℕ) (l : Fin m) {j k : ℕ} (hj : j ≤ 3)
    (hk : k ≤ s+i+j) :
    total μ k (F.rightField δ (p.p h) l) ≤ z.D i * freq δ ^ j * q μ s i h / time δ := by
  rw [Frame.rightField,total_scale μ (F.second_smooth _ (p.smooth h))
    (inv_nonneg.mpr H.tpos.le),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((total_mono μ hk _).trans
    (z.second i j hj H.toRange p h l)) (inv_nonneg.mpr H.tpos.le)

lemma right_base (hh : h ∈ onBall μ s (δ^16)) (l : Fin m) :
    total μ (core I) (F.rightField δ (p.p h) l) ≤ z.D 0 * time δ := by
  have he := H.right_total p h 0 l (Nat.zero_le 3) (by have := z.high; omega : core I ≤ s+0+0)
  rw [pow_zero,mul_one,mul_div_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left (H.low_div (show q μ s 0 h ≤ δ^16 from hh))
    (zero_le_one.trans (z.hD _)))

lemma left_low (l : Fin m) : LowSize (F.leftField δ l) (1/8) := by
  apply (z.field_low (F.left_smooth δ l) (F.left_support δ l)).mono
  exact (mul_le_mul_of_nonneg_left
    (H.left_total 0 l (by have := z.high; unfold core at this; omega)) (zero_le_one.trans z.hU)).trans
      H.inputs

lemma right_low (hh : h ∈ onBall μ s (δ^16)) (l : Fin m) :
    LowSize (F.rightField δ (p.p h) l) (1/8) := by
  apply (z.field_low (F.right_smooth δ (p.smooth h) l)
    (F.right_support δ (p.inner_support H.toRange h) l)).mono
  exact (mul_le_mul_of_nonneg_left
    ((total_mono μ (Nat.le_succ _) _).trans (H.right_base p hh l)) (zero_le_one.trans z.hU)).trans
      H.inputs

variable [Nonempty I]

lemma left_eq (l : Fin m) : displacement (F.left δ l) = F.leftField δ l :=
  rep_move (F.left_smooth δ l) (F.left_support δ l)
    (fun x => ((H.left_low l).first x).trans (by norm_num))

lemma right_eq (hh : h ∈ onBall μ s (δ^16)) (l : Fin m) :
    displacement (F.right δ (p.p h) l) = F.rightField δ (p.p h) l :=
  rep_move (F.right_smooth δ (p.smooth h) l) (F.right_support δ (p.inner_support H.toRange h) l)
    (fun x => ((H.right_low p hh l).first x).trans (by norm_num))

lemma pair (hh : h ∈ onBall μ s (δ^16)) (l : Fin m) :
    Pair (F.motion l) (time δ) (F.second l (p.p h)) (F.left δ l) (F.right δ (p.p h) l) := by
  refine ⟨H.tpos,H.tiny,F.second_support l (p.inner_support H.toRange h),
    H.left_eq l,H.right_eq p hh l,?_⟩
  rw [H.right_eq p hh l]
  exact (H.right_low p hh l).value

lemma left_N (i : ℕ) (l : Fin m) : N μ s i (F.left δ l) ≤ z.D i * time δ := by
  rw [N,H.left_eq]
  exact (order_le_total μ le_rfl _).trans (H.left_total i l (Nat.le_succ _))

lemma right_N (hh : h ∈ onBall μ s (δ^16)) (i : ℕ) (l : Fin m) :
    N μ s i (F.right δ (p.p h) l) ≤ z.D i * q μ s i h / time δ := by
  rw [N,H.right_eq p hh]
  apply (order_le_total μ le_rfl _).trans
  simpa only [pow_zero,mul_one,Nat.add_zero] using H.right_total p h i l (Nat.zero_le 3) le_rfl

lemma left_small (l : Fin m) :
    SmallMap (asHomeo (F.left δ l)) (displacement (F.left δ l)) := by
  apply disk_smallMap
  rw [H.left_eq]
  exact fun x => ((H.left_low l).first x).trans (by norm_num)

lemma right_small (hh : h ∈ onBall μ s (δ^16)) (l : Fin m) :
    SmallMap (asHomeo (F.right δ (p.p h) l)) (displacement (F.right δ (p.p h) l)) := by
  apply disk_smallMap
  rw [H.right_eq p hh]
  exact fun x => ((H.right_low p hh l).first x).trans (by norm_num)

end Plan.Small
end HaefligerThurston.Factor.Concrete
