import PrefixTransport
/-!
# A finite cutoff with exact Euclidean support

For the frequency balls B and C of radii T/2 and 3T/2, respectively,
the symbol at m is the fraction of j in B for which m+j lies in C.
The inverse kernel factors into two finite Dirichlet polynomials.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase.Blend
open Smooth Evaluation Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℝ}

def cube (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) :=
  Fintype.piFinset fun _ : ι => Finset.Icc (-(m:ℤ)) m

lemma cube_card (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    (cube ι m).card = (2*m+1)^Fintype.card ι := by
  rw [cube,Fintype.card_piFinset,Finset.prod_const,card_univ,Int.card_Icc]
  congr 1
  omega

lemma cube_iff {k : ι → ℤ} {m : ℕ} : k ∈ cube ι m ↔ ∀ i, |k i| ≤ (m:ℤ) := by
  simp only [cube,Fintype.mem_piFinset,mem_Icc,abs_le]

def inner (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℝ) := band ι (T/2)
def outer (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℝ) := band ι (3*T/2)

lemma inner_pos (ι : Type) [Fintype ι] [DecidableEq ι] (ht : 0 ≤ T) :
    0 < ((inner ι T).card:ℝ) := by
  apply Nat.cast_pos.mpr
  have e : freq (0:ι → ℤ) = 0 := by ext i; simp [freq]
  exact Finset.card_pos.mpr ⟨0,band_iff.mpr (by rw [e,norm_zero];positivity)⟩

def base (ι : Type) [Fintype ι] : ℝ := 9*(Fintype.card ι+1:ℝ)

lemma lower (ι : Type) [Fintype ι] [DecidableEq ι] (ht : 0 ≤ T) :
    (T/(2*(Fintype.card ι+1:ℝ)))^Fintype.card ι ≤ ((inner ι T).card:ℝ) := by
  let d := (Fintype.card ι:ℝ)
  let u := T/(2*(d+1))
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hu : 0 ≤ u := by unfold u;positivity
  have hs : cube ι ⌊u⌋₊ ⊆ inner ι T := by
    intro k hk
    rw [cube_iff] at hk
    apply band_iff.mpr
    have e (i : ι) : ‖freq k i‖ ≤ u := by
      change ‖(k i:ℝ)‖ ≤ _
      rw [Real.norm_eq_abs,←Int.cast_abs]
      apply (Int.cast_le (R:=ℝ) |>.mpr (hk i)).trans
      rw [Int.cast_natCast];exact Nat.floor_le hu
    apply (vector_norm e).trans
    change d * u ≤ T / 2
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)) hu).trans
    unfold u
    field_simp
    exact le_rfl
  apply le_trans _ (Nat.cast_le.mpr (Finset.card_le_card hs))
  rw [cube_card,Nat.cast_pow]
  apply pow_le_pow_left₀ hu
  push_cast
  exact (Nat.lt_floor_add_one u).le.trans (by linarith [Nat.cast_nonneg (α:=ℝ) ⌊u⌋₊])

lemma ratio (ι : Type) [Fintype ι] [DecidableEq ι] (ht : 1 ≤ T) :
    ((outer ι T).card:ℝ) ≤ (base ι)^Fintype.card ι * (inner ι T).card := by
  apply (band_size ι (show 1 ≤ 3*T/2 by linarith)).trans
  have h : 0 ≤ base ι := by unfold base;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower ι (zero_le_one.trans ht)) (pow_nonneg h _))
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold base
  field_simp
  all_goals linarith

omit [Fintype ι] [DecidableEq ι] in
lemma freq_add (k j : ι → ℤ) : freq (k+j) = freq k + freq j := by
  ext i; simp [freq]

lemma sum_inner {j k : ι → ℤ} (hj : j ∈ inner ι T) (hk : ‖freq k‖ ≤ T) :
    k+j ∈ outer ι T := by
  have h := band_iff.mp hj
  apply band_iff.mpr
  rw [freq_add]
  exact (norm_add_le _ _).trans (by linarith)

lemma sub_outer {j k : ι → ℤ} (hj : j ∈ inner ι T) (hk : k ∈ outer ι T) :
    ‖freq (k-j)‖ ≤ 2*T := by
  rw [sub_eq_add_neg,freq_add,neg_freq]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  linarith [band_iff.mp hj,band_iff.mp hk]

lemma inside_outer {j : ι → ℤ} (hj : j ∈ inner ι T) : j ∈ outer ι T :=
  band_iff.mpr (by linarith [band_iff.mp hj,norm_nonneg (freq j)])

def count (T : ℝ) (m : ι → ℤ) :=
  ((inner ι T).filter (fun j => m+j ∈ outer ι T)).card

def fraction (T : ℝ) (m : ι → ℤ) : ℝ := count T m / ((inner ι T).card:ℝ)

lemma fraction_bounds (ht : 0 ≤ T) (m : ι → ℤ) : fraction T m ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (by positivity) (inner_pos ι ht).le,?_⟩
  rw [fraction,div_le_iff₀ (inner_pos ι ht),one_mul]
  exact Nat.cast_le.mpr (card_filter_le _ _)

lemma plateau (ht : 0 ≤ T) (m : ι → ℤ) (hm : ‖freq m‖ ≤ T) : fraction T m = 1 := by
  rw [fraction,count,filter_eq_self.mpr (fun j hj => sum_inner hj hm)]
  exact div_self (inner_pos ι ht).ne'

lemma off (m : ι → ℤ) (hm : 2*T < ‖freq m‖) : fraction T m = 0 := by
  have e (j) (hj : j ∈ inner ι T) : m+j ∉ outer ι T :=
    fun h => hm.not_ge (by simpa using sub_outer hj h)
  rw [fraction,count,filter_eq_empty_iff.mpr e,card_empty,Nat.cast_zero,zero_div]

def cutoff (ι : Type) [Fintype ι] [DecidableEq ι] (ht : 0 ≤ T) : Cutoff ι T where
  χ m := fraction T m
  core m hm := by rw [plateau ht _ hm,Complex.ofReal_one]
  outer m hm := by rw [off m (lt_of_not_ge (mt mem_box hm)),Complex.ofReal_zero]
  bound m := by
    obtain ⟨u,v⟩ := fraction_bounds ht m
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith

end HaefligerThurston.Prefix.Phase.Blend
