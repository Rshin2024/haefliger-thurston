import RowsClock
import RapidForward
import RapidCell

/-! Passing from exponential bounds in the stage to polynomial
estimates in the physical row and column indices. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Assembly
open Filter Real

def bill (z : Row) := wt z.1 + (z.2:ℝ) + 1

lemma bill_pos (z : Row) : 0 < bill z := by
  have h := wt_nn z.1
  unfold bill; positivity

variable (B : Book) (m : ℕ)

def stamp (z : Cell) : Row := (z.1,level B m z.2.1)
def factor : ℝ := 1 + log (mass B m 0) + log (ratio B)

lemma factor_pos : 0 < factor B m := by
  have p : 1 ≤ (mass B m 0:ℝ) := by exact_mod_cast mass_pos B m 0
  have q : 1 ≤ (ratio B:ℝ) := by exact_mod_cast ratio_pos B
  unfold factor
  linarith [log_nonneg p,log_nonneg q]

lemma address (z : Cell) (h : z.2.2 ≤ 2*span B m (level B m z.2.1)) :
    clock z ≤ factor B m * bill (stamp B m z) := by
  obtain ⟨ν,r,j⟩ := z
  let i := level B m r
  change j ≤ 2*span B m i at h
  have a : ν+r+j+1 ≤ (ν+1)*(mass B m 0 * ratio B ^ (i+1)) := by
    apply le_trans _ (Nat.mul_le_mul_left (ν+1) (address_mass B m r))
    change _ ≤ (ν+1)*(r+2*span B m i+1)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  have b : ((ν+r+j:ℕ):ℝ) + 1 ≤
      (ν+1:ℝ)*((mass B m 0:ℝ)*(ratio B:ℝ)^(i+1)) := by exact_mod_cast a
  have c := log_le_log (by positivity) b
  have p : 1 ≤ (mass B m 0:ℝ) := by exact_mod_cast mass_pos B m 0
  have q : 1 ≤ (ratio B:ℝ) := by exact_mod_cast ratio_pos B
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,Nat.cast_add i 1,Nat.cast_one] at c
  change wt (ν+r+j) ≤ factor B m * (wt ν+(i:ℝ)+1)
  apply c.trans
  change wt ν + (log (mass B m 0) + ((i:ℝ)+1) * log (ratio B)) ≤ _
  unfold factor
  have hn := wt_nn ν
  have u := log_nonneg p
  have v := log_nonneg q
  nlinarith [mul_nonneg hn u,mul_nonneg hn v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) u]

theorem pull_back {a : Row → ℝ} {x : Cell → ℝ} (h : Rates.Rapid bill a)
    (e : ∀ z, x z ≤ 0 ∨ (z.2.2 ≤ 2*span B m (level B m z.2.1) ∧ x z ≤ a (stamp B m z))) :
    Rates.Rapid clock x := by
  intro M hm
  obtain ⟨c,hc,u⟩ := h (M*factor B m) (mul_pos hm (factor_pos B m))
  refine ⟨c,hc,fun z => ?_⟩
  rcases e z with k|⟨i,k⟩
  · exact k.trans (by positivity)
  · refine (k.trans (u _)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hc)
    linarith [mul_le_mul_of_nonneg_left (address B m z i) hm.le]

end HaefligerThurston.Rows
