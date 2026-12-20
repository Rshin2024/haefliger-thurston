import RapidScale
import Mathlib.Data.Finset.Prod

/-! Polynomial counting for the three indices, including arbitrary
multiplicity in either of the two grid directions. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric Real

abbrev Cell := ℕ × Index
def number (z : Cell) := z.1 + z.2.1 + z.2.2
def clock (z : Cell) := wt (number z)

lemma clock_nn (z : Cell) : 0 ≤ clock z := wt_nn _
lemma outer (z : Cell) : wt z.1 ≤ clock z := wt_mono (by unfold number;omega)
lemma inner (z : Cell) : wt (z.2.1+z.2.2) ≤ clock z := wt_mono (by unfold number;omega)

theorem growth : Rates.Growth (Prod.fst : Cell → ℕ) clock := by
  refine ⟨1,2,by norm_num,by norm_num,?_⟩
  intro u a t _ h
  let k := ⌊exp t⌋₊
  have cap (i : Cell) (hi : i ∈ u) : number i + 1 ≤ k := by
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_one,←log_le_iff_le_exp (by positivity)]
    exact (h i hi).2
  have sm : u.card ≤ ((Finset.range k) ×ˢ (Finset.range k)).card := by
    apply Finset.card_le_card_of_injOn (Prod.snd : Cell → Index)
    · intro i hi
      have he := cap i hi
      unfold number at he
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
    · intro i hi j hj e
      exact Prod.ext ((h i hi).1.trans (h j hj).1.symm) e
  rw [Finset.card_product,Finset.card_range] at sm
  rw [one_mul,two_mul,exp_add]
  apply (Nat.cast_le (α:=ℝ) |>.mpr sm).trans
  rw [Nat.cast_mul]
  have b : (k:ℝ) ≤ exp t := Nat.floor_le (exp_pos _).le
  exact mul_le_mul b b (by positivity) (exp_pos _).le

lemma wt_advance (i j : ℕ) (h : i ≤ j+1) : wt i ≤ wt j + log 2 := by
  have h' : (i:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast h
  rw [wt,wt,←log_mul (by positivity) (by norm_num)]
  exact log_le_log (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) j)])

lemma transfer {a : Cell → ℝ} (h : Rates.Rapid clock a) (f : Cell → Cell)
    (hf : ∀ z, number z ≤ number (f z)+1) :
    Rates.Rapid clock (a ∘ f) := by
  intro M hm
  obtain ⟨C,hc,b⟩ := h M hm
  refine ⟨C * exp (M*log 2),by positivity,fun z => (b (f z)).trans ?_⟩
  rw [mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  apply exp_le_exp.mpr
  unfold clock
  linarith [mul_le_mul_of_nonneg_left (wt_advance _ _ (hf z)) hm.le]

end HaefligerThurston.Rapid
