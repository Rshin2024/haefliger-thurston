import FourierCost
/-!
# Fourier radii, allowances and the active clock range

The numerical test is imposed at every affordable depth. Exact
translation symmetries are retained at all depths. The active predicate
through any prescribed finite depth is a single explicit inequality.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus

structure Schedule (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) where
  t : ℝ
  h : ℝ
  R : ℝ
  limits : Graded.Range t H.val h R
  sym : Set (Space ι)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j : ℕ}
    {t h r R S : ℝ} {x y : Stage ι H n} {g : Torus.Field ι}

abbrev F (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) := Stage ι H n
abbrev depth (n : ℕ) := n+2

def supported (S : Set (Space ι)) (x : F ι H n) :=
  ∀ v ∈ S, Stage.Fixed v x

def commutes (S : Set (Space ι)) (g : Torus.Field ι) :=
  ∀ v ∈ S, Torus.Commutes v g

omit [DecidableEq ι] in
lemma widen_bound (hr : h≤r) (ht : 0≤t) (hs : R≤S) (u : Stage.Bound (n+2) t h R x) :
    Stage.Bound (n+2) t r S x := by
  have a := u.enlarge ht hs
  intro i k hk
  exact ⟨(a i k hk).1,fun m hm => (a i k hk).2.1 m
    ((mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k)).trans_lt hm),(a i k hk).2.2⟩

omit [DecidableEq ι] in
lemma widen_pair (hr : h≤r) (ht : 0≤t) (hs : R≤S) (u : Stage.PairBound (n+2) t h R x y) :
    Stage.PairBound (n+2) t r S x y :=
  ⟨widen_bound hr ht hs u.left,widen_bound hr ht hs u.right,
    u.near.mono (mul_le_mul_of_nonneg_left hs (pow_nonneg ht _))⟩

omit [DecidableEq ι] in
lemma effective {x : F ι H n} (u : Stage.Bound (n+2) t h R x) :
    Effective t H.val h R (n+2) x.jet :=
  ⟨fun a _ => x.valid.regular a,u⟩

omit [DecidableEq ι] in
lemma widen_map (hr : h≤r) (ht : 0≤t) (hs : R≤S)
    (u : Represents t H.val h R (n+2) x.jet g) :
    Represents t H.val r S (n+2) x.jet g :=
  ⟨effective (x:=x) (widen_bound hr ht hs u.fits),
    u.close.mono (mul_le_mul_of_nonneg_left hs (pow_nonneg ht _))⟩

namespace Schedule
variable (s : Schedule ι H n)

def bound (k : ℕ) := s.R ^ (exponent ι n ^ k)
def rad (k : ℕ) := min H.val ((((n+2:ℕ):ℝ)^k)*s.h)
def Live (k : ℕ) := s.t * s.bound (k+1) ≤ 1

omit [DecidableEq ι] in
lemma pos : 0 < s.t := s.limits.pos

omit [DecidableEq ι] in
lemma unit : s.t ≤ 1 := s.limits.unit

lemma bound_zero : s.bound 0 = s.R := by simp [bound]
lemma bound_next (k : ℕ) : s.bound (k+1) = s.bound k ^ exponent ι n := by
  rw [bound,bound,pow_succ,pow_mul]

lemma bound_mono : Monotone s.bound := by
  intro k j hk
  exact pow_le_pow_right₀ (by linarith [s.limits.large])
    (Nat.pow_le_pow_right (exponent_pos ι n) hk)

lemma big (k : ℕ) : 2 ≤ s.bound k :=
  s.limits.large.trans (s.bound_zero ▸ s.bound_mono (Nat.zero_le k))

lemma nn (k : ℕ) : 0 ≤ s.bound k := by linarith [s.big k]

omit [DecidableEq ι] in
lemma rad_zero : s.rad 0 = s.h := by simp [rad,min_eq_right s.limits.outer]

omit [DecidableEq ι] in
lemma rad_mono : Monotone s.rad := by
  intro k j hk
  apply min_le_min_left
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ n+2 by omega)) hk) (zero_le_one.trans s.limits.inner)

omit [DecidableEq ι] in
lemma rad_next (k : ℕ) :
    s.rad (k+1) = min H.val (((n+2:ℕ):ℝ)*s.rad k) := by
  have hn : (1:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+2 by omega)
  have hh := le_mul_of_one_le_left (zero_le_one.trans H.property) hn
  rw [rad,rad,pow_succ',mul_assoc,mul_min_of_nonneg _ _ (zero_le_one.trans hn),
    ←min_assoc,min_eq_left hh]

lemma range (k : ℕ) : Graded.Range s.t H.val (s.rad k) (s.bound k) := by
  have a := s.rad_mono (Nat.zero_le k)
  have b := s.bound_mono (Nat.zero_le k)
  rw [s.rad_zero] at a
  rw [s.bound_zero] at b
  exact ⟨s.pos,s.unit,s.limits.inner.trans a,min_le_left ..,
    s.limits.allowance.trans b,s.big k⟩

lemma live_mono (e : k≤j) (u : s.Live j) : s.Live k :=
  (mul_le_mul_of_nonneg_left (s.bound_mono (Nat.succ_le_succ e)) s.pos.le).trans u

lemma through (j : ℕ) :
    (∀ k ≤ j, s.Live k) ↔ s.t*s.R^(exponent ι n ^ (j+1)) ≤ 1 :=
  ⟨fun h => h _ le_rfl,fun h _ hk => s.live_mono hk (show s.Live j from h)⟩

lemma step (u : s.Live k) : s.t*s.bound k ^ exponent ι n ≤ 1 := by
  rw [←s.bound_next];exact u

lemma ready (u : s.Live k) :
    Stage.ready ι n H.val s.t (s.bound k+s.bound k^shortExp ι n) :=
  (prices ι n (s.range k)).ready s.pos.le (s.step u)

lemma gentle (u : s.Live k) : Torus.gentle ι (n+2) H.val s.t (s.bound k) :=
  Stage.gentle_of_ready s.pos.le
    (le_add_of_nonneg_right (pow_nonneg (s.nn k) _)) (s.ready u)

lemma logs_small (u : s.Live k) : s.t*s.bound k^logExp ι n ≤ 1 :=
  (prices ι n (s.range k)).logs_small s.pos.le (s.nn k) (s.step u)

lemma chart_bound (u : s.Live k) : s.t*work ι H.val (s.bound k) (n+2) ≤ 1/4 := by
  have e := (mul_le_mul_of_nonneg_left (prices ι n (s.range k)).chart s.pos.le).trans (s.step u)
  linarith

end Schedule
end HaefligerThurston.Fourier
