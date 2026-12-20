import FourierGraphSelectors
/-!
# An evenly spaced concrete choice of cuts containing the half-period
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

def count (p : ℕ) := 2*(p+3)
abbrev Cuts (p : ℕ) := Fin (count p)
def center (p : ℕ) (i : Cuts p) := -(i.val:ℝ)/(count p:ℝ)
def band (p : ℕ) := 1 / (8*(count p:ℝ))
def primary (p : ℕ) : Cuts p := ⟨p+3,by unfold count;omega⟩

lemma count_pos (p : ℕ) : 0<count p := by unfold count;omega
lemma count_ge (p : ℕ) : 2*(p+2)<Fintype.card (Cuts p) := by
  rw [Fintype.card_fin];unfold count;omega

lemma half (p : ℕ) : center p (primary p) = -(1/2:ℝ) := by
  unfold center primary count
  dsimp only
  push_cast
  field_simp

lemma range (p : ℕ) (i : Cuts p) : center p i ∈ Set.Ioc (-1:ℝ) 0 := by
  have h : (0:ℝ)<count p := Nat.cast_pos.mpr (count_pos p)
  have a : (i.val:ℝ)<count p := by exact_mod_cast i.isLt
  rw [Set.mem_Ioc,center,lt_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

lemma gap {p : ℕ} {i j : Cuts p} (e : i≠j) (k : ℤ) :
    (1:ℝ) ≤ |(j.val:ℝ)-i.val+k*count p| := by
  have hi : (i.val:ℤ) < count p := by exact_mod_cast i.isLt
  have hj : (j.val:ℤ) < count p := by exact_mod_cast j.isLt
  have he : (i.val:ℤ)≠j.val := by exact_mod_cast (fun h => e (Fin.ext h) : i.val≠j.val)
  have hn : (1:ℤ) ≤ |(j.val:ℤ)-i.val+k*count p| := by
    by_contra! h
    have ha := abs_lt.mp h
    rcases lt_trichotomy k 0 with h|h|h
    · have hh := mul_le_mul_of_nonneg_right (by omega : k≤-1)
        (Int.natCast_nonneg (count p));omega
    · rw [h,zero_mul] at ha;omega
    · have hh := mul_le_mul_of_nonneg_right (by omega : 1≤k)
        (Int.natCast_nonneg (count p));omega
  exact_mod_cast hn

lemma spaced (p : ℕ) : Spaced (center p) (band p) := by
  have h : (1:ℝ)≤count p := by exact_mod_cast count_pos p
  have hp : (0:ℝ)<count p := zero_lt_one.trans_le h
  refine ⟨by unfold band;positivity,?_,?_⟩
  · rw [band,div_le_iff₀ (by positivity)];linarith
  intro i j e k
  have ha := gap e k
  unfold band center
  apply lt_of_mul_lt_mul_right _ hp.le
  conv_rhs => rhs;rw [←abs_of_pos hp]
  rw [←abs_mul]
  have he : (-(i.val:ℝ)/count p - -(j.val:ℝ)/count p + k)*count p =
      j.val - (i.val:ℝ)+k*count p := by field_simp;ring
  rw [he]
  exact lt_of_lt_of_le (by field_simp;norm_num) ha

end HaefligerThurston.Fourier.Graph
