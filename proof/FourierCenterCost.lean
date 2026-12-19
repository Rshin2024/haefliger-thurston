import FourierCenterTests
/-!
# One polynomial price for the whole balanced central layer

At the terminal tensor depth, 2^heightLoss is polynomial in the number
of frequency pairs. All prices here are chosen before the radius and
the clock. They also pay for rows, restoration, and the initial stage.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset

def stages (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :=
  Nat.clog 2 (Fintype.card (Key ι H m))

def height (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m p : ℕ) :=
  Test.heightLoss p (stages ι H m)

def width (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m p : ℕ) :=
  Test.leafWidth p (stages ι H m)

def axisCost (ι : Type) [Fintype ι] (H : Radius) (m : ℕ) := loss ι (Stage.topRadius H m)

def returnCost (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n p : ℕ) (R : ℝ) :=
  restoredCost ι H n (amount (centerCost ι H n R) (height ι H (n+1) p))
    (baseCost ι H n R)

def testCost (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m p : ℕ) (R : ℝ) :=
  axisCost ι H m * (amount R 1 + amount R (height ι H m p))

def charge (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (N p m : ℕ) (R : ℝ) :=
  Stage.productPrice ι N m R + returnCost ι H m p R + testCost ι H m p R

variable {ι P : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {N p j n m : ℕ} {R : ℝ}

lemma key_positive (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :
    0 < Fintype.card (Key ι H m) := Fintype.card_pos_iff.mpr (nonempty ..)

lemma depth_bound (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m p : ℕ) :
    (2:ℝ)^height ι H m p ≤ (2*Graded.count ι (Stage.topRadius H m))^(2*(p+1)) := by
  have e : (2:ℝ)^height ι H m p ≤ (2*(Fintype.card (Key ι H m):ℝ))^(2*(p+1)) := by
    exact_mod_cast Block.polynomial_shift (p:=p) (key_positive ι H m)
  exact e.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (key_count ι H m) (by norm_num)) _)

lemma width_bound (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m p : ℕ) :
    (width ι H m p : ℝ) ≤ (2*Graded.count ι (Stage.topRadius H m))^Block.exponent p := by
  have e : (width ι H m p:ℝ) ≤ (2*(Fintype.card (Key ι H m):ℝ))^Block.exponent p := by
    exact_mod_cast Block.polynomial (p:=p) (key_positive ι H m)
  exact e.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (key_count ι H m) (by norm_num)) _)

namespace Price
structure Instance where
  H : Radius
  t : ℝ
  h : ℝ
  R : ℝ
  valid : Graded.Range t H.val h R

def s (ι : Type) [Fintype ι] (N : ℕ) : Parameters Instance ι (N+2) :=
  scales ι N Instance.t (fun i => i.H.val) Instance.h Instance.R (fun _ => Set.univ) Instance.valid

abbrev Cheap (ι : Type) [Fintype ι] (N : ℕ) (f : Instance → ℝ) := Cost (s ι N) f

lemma depth (ι : Type) [Fintype ι] [DecidableEq ι] (N m p : ℕ) :
    Cheap ι N (fun i => 2^height ι i.H m p) := by
  have h := ((Cost.const (s ι N) (by norm_num : (0:ℝ) ≤ 2)).mul
    (count_cost (s ι N) (m+1))).pow (2*(p+1))
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨fun _ => by positivity,n,fun i => (depth_bound ι i.H m p).trans (hn i)⟩

lemma axis (ι : Type) [Fintype ι] (N m : ℕ) : Cheap ι N (fun i => axisCost ι i.H m) :=
  ((Cost.const (s ι N) (Nat.cast_nonneg (m+1))).mul (Cost.radius (s ι N))).loss

omit [DecidableEq ι] in
lemma section_cost (m : ℕ) {f : Instance → ℝ} (h : Cheap ι N f) :
    Cheap ι N (fun i => sectionCost m (f i)) :=
  (Cost.const (s ι N) (by positivity : 0 ≤ 1+2*((m+2:ℕ):ℝ))).mul h

lemma base (ι : Type) [Fintype ι] (N n : ℕ) :
    Cheap ι N (fun i => baseCost ι i.H n i.R) := by
  have r := Cost.allowance (s ι N)
  have h := (((Cost.radius (s ι N)).nominal (n+1+2)).loss).mul r
  exact r.add ((Cost.const _ (by positivity : 0 ≤ 2*((n+1+2:ℕ):ℝ))).mul h)

lemma center (ι : Type) [Fintype ι] (N n : ℕ) :
    Cheap ι N (fun i => centerCost ι i.H n i.R) :=
  (Cost.allowance (s ι N)).add (section_cost n (base ι N n))

lemma returns (ι : Type) [Fintype ι] [DecidableEq ι] (N n p : ℕ) :
    Cheap ι N (fun i => returnCost ι i.H n p i.R) :=
  ((axis ι N (n+1)).mul ((depth ι N (n+1) p).mul (center ι N n))).add
    (section_cost n (base ι N n))

lemma test (ι : Type) [Fintype ι] [DecidableEq ι] (N m p : ℕ) :
    Cheap ι N (fun i => testCost ι i.H m p i.R) := by
  have r := Cost.allowance (s ι N)
  exact (axis ι N m).mul (((Cost.const _ (by positivity : 0 ≤ (2:ℝ)^1)).mul r).add
    ((depth ι N m p).mul r))

lemma product (ι : Type) [Fintype ι] [DecidableEq ι] (N m : ℕ) :
    Cheap ι N (fun i => Stage.productPrice ι N m i.R) := by
  have r := Cost.allowance (s ι N)
  have a := (Cost.const _ (by norm_num : (0:ℝ) ≤ 4)).mul (r.pow (uniform_product ι m).choose)
  have b := (Cost.const _ (by norm_num : (0:ℝ) ≤ 12)).mul r
  exact (r.pow (Stage.short_product ι N).choose).add (a.add b)

lemma all (ι : Type) [Fintype ι] [DecidableEq ι] (N p : ℕ) :
    Cheap ι N (fun i => ∑ m ∈ range (N+1), charge ι i.H N p m i.R) := by
  apply Cost.sum _ (v:=fun m (i : Instance) => charge ι i.H N p m i.R)
  exact fun m _ => ((product ι N m).add (returns ι N m p)).add (test ι N m p)

end Price
end HaefligerThurston.Fourier.Center
