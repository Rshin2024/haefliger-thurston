import FourierInitialNet
/-!
# Explicit uniform graph size and path length through every lower degree
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Initial
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Mix

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m L r : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b c d : Actual ι} {f : Bool} {z : Profile} {P : Wall.Price}
  {h : I → ℕ} {x : I →₀ Normal (Actual ι)} {δ ε : ℝ}

open Wall.Tuples.Paired Real
variable {N : Net (Actual ι)} {B : Finset (Actual ι × Actual ι)}
  {R C W θ : ℝ} {q A : ℕ} {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}

lemma count {G : Type} [Group G] (N : Net G) (B : Finset (G×G)) (i : ℕ)
    (h : 2≤R) (a : (N.points.card:ℝ) ≤ R) (b : (B.card:ℝ) ≤ R) :
    ((descend N B i).points.card:ℝ) ≤ R^(3^i) := by
  induction i with
  | zero => simpa [descend]
  | succ i ih =>
    let D := descend N B i
    let V := R^(3^i)
    have hr : R≤V := le_self_pow₀ (by linarith) (by positivity)
    have hn : 0≤V := by linarith
    have e := D.next_size B
    have hv : ((D.next B).points.card:ℝ) ≤ (D.points.card:ℝ)*D.points.card + B.card*D.points.card :=
      by exact_mod_cast e
    rw [descend,pow_succ,pow_mul]
    apply hv.trans
    apply (add_le_add (mul_le_mul ih ih (by positivity) hn)
      (mul_le_mul (b.trans hr) ih (by positivity) hn)).trans
    change V*V+V*V ≤ V^3
    linarith [mul_le_mul_of_nonneg_left (h.trans hr) (sq_nonneg V)]

def gain (C : ℝ) (p : ℕ) := 2*9^p*C^(3^p)
def width (q p : ℕ) := q*3^p

omit [DecidableEq ι] in
lemma price_path (hC : 2≤C*(2+L:ℝ)^q)
    (a : (N.points.card:ℝ) ≤ C*(2+L:ℝ)^q) (b : (B.card:ℝ) ≤ C*(2+L:ℝ)^q)
    (j : i≤p) (hl : l≤2*(descend N B i).points.card) :
    ((l*9^i:ℕ):ℝ) ≤ gain C p*(2+L:ℝ)^width q p := by
  let R := C*(2+L:ℝ)^q
  have e := (count N B i hC a b).trans
    (pow_le_pow_right₀ (by linarith : 1≤R) (Nat.pow_le_pow_right (by decide) j))
  have h : (l:ℝ) ≤ 2*((descend N B i).points.card:ℝ) := by exact_mod_cast hl
  have w := h.trans (mul_le_mul_of_nonneg_left e (by norm_num))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (mul_le_mul w (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤9) j)
    (by positivity) ((Nat.cast_nonneg _).trans w)).trans
  unfold gain width
  rw [mul_pow,pow_mul]
  exact le_of_eq (by ring)

omit [DecidableEq ι] in
lemma coarse_bound (hε : ε≤C*Tower.scale X m^2) (hc : 9^p*C≤exp (X.T m))
    (hp : i≤p) : 9^i*ε ≤ Tower.scale X m := by
  have e := mul_le_mul_of_nonneg_left hε (by positivity : (0:ℝ)≤9^i)
  by_cases he : 0≤ε
  · have hC := nonneg_of_mul_nonneg_left (he.trans hε) (pow_pos (scale_pos _ _) _)
    rw [←mul_assoc] at e
    apply e.trans
    apply (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤9) hp) hC).trans hc)
      (pow_nonneg (scale_pos X m).le _)).trans
    rw [Tower.scale,←exp_nat_mul,←exp_add]
    exact le_of_eq (by norm_num;ring_nf)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge he)).trans (scale_pos _ _).le

end HaefligerThurston.Fourier.Tower.Initial
