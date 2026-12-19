import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Smooth monotone staircases with disjoint regions of variation. -/
noncomputable section
namespace SmoothTransport.Box.Fold
open scoped ContDiff Topology
open Set Filter

def FlatAt (f : ℝ → ℝ) (x : ℝ) := ∀ᶠ y in 𝓝 x, f y = f x

structure Stair (N : ℕ) (ε : ℝ) where
  f : Fin N → ℝ → ℝ
  smooth : ∀ a, ContDiff ℝ ∞ (f a)
  mono : ∀ a, Monotone (f a)
  zero : ∀ a, f a 0 = 0
  one : ∀ a, f a 1 = 1
  close : ∀ a x, x ∈ Icc (0 : ℝ) 1 → |f a x - x| < ε
  separate : ∀ x a b, ¬ FlatAt (f a) x → ¬ FlatAt (f b) x → a = b

namespace Stair
variable {N L : ℕ}

private def label (a : Fin N) (j : ℕ) := N*j+a.val

private lemma label_lt {j k : ℕ} (a : Fin N) (h : j < k) : label a j < N*k := by
  calc
    _ < N*j+N := Nat.add_lt_add_left a.isLt _
    _ = N*(j+1) := (Nat.mul_succ _ _).symm
    _ ≤ N*k := Nat.mul_le_mul_left N h

private lemma label_inj (a b : Fin N) (j k : ℕ) (h : label a j = label b k) : a = b := by
  rcases lt_trichotomy j k with h'|rfl|h'
  · exact ((label_lt a h').not_ge ((Nat.le_add_right (N*k) b.val).trans_eq h.symm)).elim
  · exact Fin.ext (Nat.add_left_cancel h)
  exact ((label_lt b h').not_ge ((Nat.le_add_right (N*j) a.val).trans_eq h)).elim

private def phase (L : ℕ) (a : Fin N) (j : ℕ) (x : ℝ) :=
  2 * ((N:ℝ) * (x * L) - label a j)

private def ramp (L : ℕ) (a : Fin N) (j : ℕ) (x : ℝ) :=
  Real.smoothTransition (phase L a j x)

private def stairs (L : ℕ) (a : Fin N) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range L, ramp L a j x) / L

private lemma phase_smooth (L : ℕ) (a : Fin N) (j : ℕ) : ContDiff ℝ ∞ (phase L a j) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_id.mul contDiff_const)).sub contDiff_const)

private lemma stairs_smooth (L : ℕ) (a : Fin N) : ContDiff ℝ ∞ (stairs L a) := by
  unfold stairs
  simp only [div_eq_mul_inv]
  exact (ContDiff.sum fun j _ => Real.smoothTransition.contDiff.comp (phase_smooth L a j)).mul
    contDiff_const

private lemma stairs_mono (L : ℕ) (a : Fin N) : Monotone (stairs L a) := by
  intro x y h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
  apply Finset.sum_le_sum
  intro j _
  apply Real.smoothTransition.monotone
  unfold phase
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
      (Nat.cast_nonneg L)) (Nat.cast_nonneg N)) le_rfl) (by norm_num)

private lemma ramp_sample (hL : 0 < (L:ℝ)) (a : Fin N) (j k : ℕ) :
    ramp L a j ((k:ℝ) / L) = if j < k then 1 else 0 := by
  rw [ramp,phase,div_mul_cancel₀ _ hL.ne']
  split
  · rename_i h
    apply Real.smoothTransition.one_of_one_le
    have : (label a j:ℝ) + 1 ≤ (N:ℝ)*k := by exact_mod_cast label_lt a h
    linarith
  rename_i h
  apply Real.smoothTransition.zero_of_nonpos
  have : (N:ℝ)*k ≤ label a j := by
    exact_mod_cast (Nat.mul_le_mul_left N (le_of_not_gt h)).trans
      (Nat.le_add_right (N*j) a.val)
  linarith

private lemma sample (hL : 0 < (L:ℝ)) (a : Fin N) {k : ℕ} (h : k ≤ L) :
    stairs L a ((k:ℝ) / L) = (k:ℝ) / L := by
  have he : {j ∈ Finset.range L | j < k} = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right,fun hj => ⟨hj.trans_le h,hj⟩⟩
  simp only [stairs,ramp_sample hL, Finset.sum_boole, he, Finset.card_range]

private lemma at_one (hL : 0 < (L:ℝ)) (a : Fin N) : stairs L a 1 = 1 := by
  simpa only [div_self hL.ne'] using sample hL a (le_refl L)

private lemma error (hL : 0 < (L:ℝ)) (a : Fin N) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    |stairs L a x - x| ≤ 1/(L:ℝ) := by
  let k := ⌊x * L⌋₊
  have hxl := mul_le_of_le_one_left hL.le h.2
  have hk : k ≤ L := Nat.floor_le_of_le hxl
  have lower : (k:ℝ) / L ≤ x :=
    (div_le_iff₀ hL).mpr (Nat.floor_le (mul_nonneg h.1 hL.le))
  have upper : x < ((k:ℝ)+1)/L := (lt_div_iff₀ hL).mpr (Nat.lt_floor_add_one _)
  have ha := stairs_mono L a lower
  rw [sample hL a hk] at ha
  have hb : stairs L a x ≤ ((k:ℝ)+1)/L := by
    rcases hk.eq_or_lt with hk'|hk'
    · exact (stairs_mono L a h.2).trans ((at_one hL a).le.trans
        ((one_le_div hL).mpr (by rw [hk']; linarith)))
    exact (stairs_mono L a upper.le).trans_eq (by
      simpa only [Nat.cast_add,Nat.cast_one] using sample hL a (show k+1 ≤ L from hk'))
  rw [add_div] at upper hb
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma phase_witness {x : ℝ} (a : Fin N) (h : ¬ FlatAt (stairs L a) x) :
    ∃ j, phase L a j x ∈ Icc (0:ℝ) 1 := by
  by_contra! hx
  apply h
  have hn (j : ℕ) : ∀ᶠ y in 𝓝 x, ramp L a j y = ramp L a j x := by
    have hc := (phase_smooth L a j).continuous.continuousAt (x := x)
    rcases not_and_or.mp (show ¬ (0 ≤ phase L a j x ∧ phase L a j x ≤ 1) from hx j)
      with hl|hr
    · filter_upwards [hc.eventually (gt_mem_nhds (lt_of_not_ge hl))] with y hy
      exact (Real.smoothTransition.zero_of_nonpos (le_of_lt hy)).trans
        (Real.smoothTransition.zero_of_nonpos (lt_of_not_ge hl).le).symm
    filter_upwards [hc.eventually (lt_mem_nhds (lt_of_not_ge hr))] with y hy
    exact (Real.smoothTransition.one_of_one_le (le_of_lt hy)).trans
      (Real.smoothTransition.one_of_one_le (lt_of_not_ge hr).le).symm
  filter_upwards [(eventually_all_finset (Finset.range L)).mpr (fun j _ => hn j)] with y hy
  exact congrArg (fun z : ℝ => z / L) (Finset.sum_congr rfl hy)

private lemma unique (L : ℕ) (x : ℝ) (a b : Fin N)
    (ha : ¬ FlatAt (stairs L a) x) (hb : ¬ FlatAt (stairs L b) x) : a = b := by
  obtain ⟨j,hj⟩ := phase_witness a ha
  obtain ⟨k,hk⟩ := phase_witness b hb
  rw [mem_Icc,phase] at hj hk
  refine label_inj a b j k ?_
  rcases lt_trichotomy (label a j) (label b k) with h|e|h
  · have : (label a j:ℝ)+1 ≤ label b k := by exact_mod_cast h
    linarith [hj.2,hk.1]
  · exact e
  have : (label b k:ℝ)+1 ≤ label a j := by exact_mod_cast h
  linarith [hj.1,hk.2]

theorem exists_stair (N : ℕ) {ε : ℝ} (hε : 0 < ε) : Nonempty (Stair N ε) := by
  obtain ⟨m,h⟩ := exists_nat_one_div_lt hε
  let L := m+1
  have hL : 0 < (L:ℝ) := by unfold L; positivity
  have hs : 1/(L:ℝ) < ε := by simpa only [L,Nat.cast_add,Nat.cast_one] using h
  refine ⟨stairs L, stairs_smooth L, stairs_mono L, ?_, at_one hL,
    fun a _ hx => (error hL a hx).trans_lt hs, unique L⟩
  intro a
  simpa using sample hL a (Nat.zero_le L)

end Stair
end SmoothTransport.Box.Fold
