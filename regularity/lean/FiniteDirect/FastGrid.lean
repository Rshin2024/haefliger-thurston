import FiniteDirect.Order
import FiniteDirect.Fast
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Algebra.Order.Floor.Ring

/-! Shift a grid separately for each of i+1 colors. At a point of the
cube boundary one coordinate is integral, so at most i grids have a
wall through the point. Within any one grid the open boxes are disjoint. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast.Grid
open Set

variable {i : ℕ}

abbrev Box (i : ℕ) := Fin (i+1) × (Fin (i+1) → ℤ)

def shift (c : Fin (i+1)) : ℝ := ((c.val : ℝ)+1)/(i+2 : ℝ)

omit [FiniteDirect.Regularity] in
lemma shift_mem (c : Fin (i+1)) : shift c ∈ Ioo (0 : ℝ) 1 := by
  have h : (c.val : ℝ) < i+1 := by exact_mod_cast c.isLt
  rw [shift, mem_Ioo]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

omit [FiniteDirect.Regularity] in
lemma shift_injective : Function.Injective (shift (i := i)) := by
  intro c d h
  have hp : (0 : ℝ) < i+2 := by positivity
  have q := (div_left_inj' hp.ne').mp (show ((c.val : ℝ)+1)/(i+2) =
    ((d.val : ℝ)+1)/(i+2) from h)
  have h' : (c.val : ℝ) = d.val := by linarith
  exact Fin.ext (by exact_mod_cast h')

def region (N : ℕ) (b : Box i) : Set (Fin (i+1) → ℝ) :=
  ⋂ j, {x | N * x j - shift b.1 ∈ Ioo (b.2 j : ℝ) (b.2 j + 1 : ℝ)}

omit [FiniteDirect.Regularity] in
lemma mem_region {N : ℕ} {b : Box i} {x : Fin (i+1) → ℝ} :
    x ∈ region N b ↔ ∀ j, N * x j - shift b.1 ∈ Ioo (b.2 j : ℝ) (b.2 j + 1 : ℝ) :=
  mem_iInter

omit [FiniteDirect.Regularity] in
lemma region_open (N : ℕ) (b : Box i) : IsOpen (region N b) := by
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_Ioo.preimage ((continuous_const.mul (continuous_apply j)).sub continuous_const)

omit [FiniteDirect.Regularity] in
lemma separate {N : ℕ} {a b : Box i} {x : Fin (i+1) → ℝ}
    (ha : x ∈ region N a) (hb : x ∈ region N b) (h : a.1 = b.1) : a = b := by
  apply Prod.ext h
  funext j
  have ea := mem_region.mp ha j
  have eb := mem_region.mp hb j
  rw [h] at ea
  exact (Int.floor_eq_iff.mpr ⟨ea.1.le,ea.2⟩).symm.trans
    (Int.floor_eq_iff.mpr ⟨eb.1.le,eb.2⟩)

omit [FiniteDirect.Regularity] in
lemma small {N : ℕ} (hN : 0 < (N : ℝ)) {b : Box i} {x y : Fin (i+1) → ℝ}
    (hx : x ∈ region N b) (hy : y ∈ region N b) : dist x y < 1/(N : ℝ) := by
  rw [dist_eq_norm,pi_norm_lt_iff (by positivity : 0 < 1/(N : ℝ))]
  intro j
  have a := mem_region.mp hx j
  have c := mem_region.mp hy j
  rw [Pi.sub_apply, Real.norm_eq_abs, lt_div_iff₀ hN, ← abs_of_pos hN,
    ← abs_mul, abs_lt]
  constructor <;> nlinarith [a.1,a.2,c.1,c.2]

omit [FiniteDirect.Regularity] in
private lemma avoids {x : Fin (i+1) → ℝ} (N : ℕ) (hx : ∃ j, |x j| = 1) :
    ∃ c : Fin (i+1), ∀ j, Int.fract ((N : ℝ) * x j) ≠ shift c := by
  by_contra! bad
  choose j hj using bad
  have he : Function.Injective j := by
    intro a b h
    apply shift_injective
    rw [← hj, ← hj, h]
  obtain ⟨k,hk⟩ := hx
  obtain ⟨c,rfl⟩ := Finite.surjective_of_injective he k
  have hz : Int.fract ((N : ℝ) * x (j c)) = 0 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hk with h|h
    · rw [h,mul_one,Int.fract_natCast]
    rw [h,mul_neg_one]
    simpa only [Int.cast_neg,Int.cast_natCast] using
      (Int.fract_intCast (R := ℝ) (-(N:ℤ)))
  exact (shift_mem c).1.ne (hz.symm.trans (hj c))

omit [FiniteDirect.Regularity] in
lemma covers {x : Fin (i+1) → ℝ} (N : ℕ) (hx : ∃ j, |x j| = 1) :
    ∃ b : Box i, x ∈ region N b := by
  obtain ⟨c,hc⟩ := avoids N hx
  refine ⟨⟨c,fun j => ⌊(N : ℝ)*x j - shift c⌋⟩,mem_region.mpr fun j => ?_⟩
  let y := (N : ℝ) * x j - shift c
  refine ⟨lt_of_le_of_ne (Int.floor_le y) ?_, Int.lt_floor_add_one y⟩
  intro hy
  have e : (N : ℝ)*x j = (⌊y⌋ : ℝ) + shift c := by dsimp [y] at *; linarith
  apply hc j
  rw [e, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨(shift_mem c).1.le,(shift_mem c).2⟩

end FiniteOrderTools.FiniteGerms.Fast.Grid
