import ThinArrayFields
import FourierHigh
/-!
# Clocks for one tower or a cofinite family of towers
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Assembly.Rates

abbrev Row (J : Type) := J × ℕ
def succ {J : Type} (q : Row J) : Row J := (q.1,q.2+1)
def start {J : Type} (ν : J) : Row J := (ν,0)

variable {J : Type}

lemma assemble {P : Row J → Prop}
    (a : ∀ᶠ ν in cofinite, P (start ν)) (b : ∀ᶠ q in cofinite, P (succ q)) :
    ∀ᶠ q in cofinite, P q := by
  apply eventually_cofinite.mpr
  apply (((eventually_cofinite.mp a).image start).union
    ((eventually_cofinite.mp b).image succ)).subset
  rintro ⟨ν,_|i⟩ h
  · exact Or.inl ⟨ν,h,rfl⟩
  · exact Or.inr ⟨(ν,i),h,rfl⟩

lemma forward : Tendsto (succ (J:=J)) cofinite cofinite :=
  (show Function.Injective (succ (J:=J)) from by
    intro p q h
    simp only [succ,Prod.mk.injEq,Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2).tendsto_cofinite

lemma bounded_recurrence {Z : Row J → ℝ} (first : ∃ C, ∀ ν, Z (start ν) ≤ C)
    (step : ∀ᶠ q in cofinite, Z (succ q) ≤ Z q) :
    ∃ B, 1 ≤ B ∧ ∀ q, Z q ≤ B := by
  obtain ⟨A,hA⟩ := first
  obtain ⟨B,hB⟩ := ((eventually_cofinite.mp step).image (fun q => Z (succ q))).exists_le
  refine ⟨max 1 (max A B),le_max_left _ _,?_⟩
  rintro ⟨ν,i⟩
  induction i with
  | zero => exact (hA ν).trans ((le_max_left _ _).trans (le_max_right _ _))
  | succ i ih =>
    by_cases e : Z (succ (ν,i)) ≤ Z (ν,i)
    · exact e.trans ih
    · exact (hB _ ⟨(ν,i),e,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

structure Clock (J : Type) where
  κ : ℝ
  first : J → ℝ
  stretch : 2 ≤ κ
  unit : ∀ ν, 1 ≤ first ν
  proper : Assembly.Rates.Proper first

namespace Clock
variable (c : Clock J)
def T (q : Row J) := c.κ ^ q.2 * c.first q.1
def t (q : Row J) := exp (-(c.T q))

lemma scale (q : Row J) : c.T (succ q) = c.κ * c.T q := by
  simp only [T,succ,pow_succ',mul_assoc]

lemma initial (ν : J) : c.T (start ν) = c.first ν := by simp [T,start]

lemma base (q : Row J) : c.first q.1 ≤ c.T q :=
  le_mul_of_one_le_left (zero_le_one.trans (c.unit _)) (one_le_pow₀ (by linarith [c.stretch]))

lemma large (q : Row J) : 1 ≤ c.T q := (c.unit _).trans (c.base q)
lemma positive (q : Row J) : 0 < c.T q := zero_lt_one.trans_le (c.large q)
lemma pos (q : Row J) : 0 < c.t q := exp_pos _
lemma small (q : Row J) : c.t q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (c.positive q).le)

lemma geometric (q : Row J) : (q.2:ℝ)+1 ≤ c.κ^q.2 := by
  have a : (q.2:ℝ)+1 ≤ (2:ℝ)^q.2 := by exact_mod_cast (Nat.lt_two_pow_self (n:=q.2))
  exact a.trans (pow_le_pow_left₀ (by norm_num) c.stretch _)

lemma index_bound (q : Row J) : (q.2:ℝ)+1 ≤ c.T q :=
  (c.geometric q).trans (le_mul_of_one_le_right
    (by have := c.stretch;positivity) (c.unit _))

lemma properT : Assembly.Rates.Proper c.T := by
  intro B
  apply ((c.proper B).prod (Set.finite_Iic ⌊B⌋₊)).subset
  intro q h
  change c.T q ≤ B at h
  exact ⟨(c.base q).trans h,Nat.le_floor (by linarith [c.index_bound q])⟩

lemma diverge : Tendsto c.T cofinite atTop := c.properT.diverge

lemma absorb {d : ℝ} (hd : 0<d) (A : ℝ) : ∀ᶠ q in cofinite, A ≤ d*c.T q := by
  filter_upwards [c.diverge.eventually (eventually_ge_atTop (A/d))] with q h
  exact (div_le_iff₀' hd).mp h

lemma pay {d : ℝ} (hd : 0<d) (A : ℝ) : ∀ᶠ q in cofinite, A ≤ exp (d*c.T q) := by
  filter_upwards [c.absorb hd A] with q h
  linarith [Real.add_one_le_exp (d*c.T q)]

def Subexp (x : Row J → ℝ) := ∀ ε : ℝ, 0<ε → ∀ᶠ q in cofinite, x q ≤ exp (ε*c.T q)

def Falling (a : ℝ) (x : Row J → ℝ) :=
  ∀ᶠ q in cofinite, x q ≤ exp (-a*c.T q)

lemma rapid {a : ℝ} {x A : Row J → ℝ} (ha : 0<a) (h : c.Falling a x)
    (e : Dominates c.T A) : Assembly.Rates.Rapid A x := by
  intro M hm
  apply Assembly.Rates.eventual zero_le_one
  filter_upwards [h,e (M/a) (by positivity)] with q hx hq
  rw [one_mul]
  apply hx.trans
  apply exp_le_exp.mpr
  rw [div_mul_eq_mul_div] at hq
  linarith [(div_le_iff₀ ha).mp hq]

end Clock
end HaefligerThurston.Fourier.Tower
