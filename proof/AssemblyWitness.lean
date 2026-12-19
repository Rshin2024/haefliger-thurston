import AssemblyScale

/-!
# Intermediate witnesses and small-step transport

Choose the witness of the actual representatives first. The
intermediate copy weight and collar cost can then be chosen by
geometric means. The slow contraction track has ceiling(w) copies.
The fast transport track has ceiling(exp(E)) copies, but one velocity
per original slot.
-/

namespace HaefligerThurston.Assembly.Rates
noncomputable section

open Filter Real

variable {I S : Type} {s : I → S} {A B C E w : I → ℝ}

lemma Proper.larger (a : Proper A) (h : ∀ i, A i ≤ B i) : Proper B :=
  fun t => (a t).subset fun i v => (h i).trans v

lemma Growth.larger (a : Growth s A) (h : ∀ i, A i ≤ B i) : Growth s B := by
  obtain ⟨c,d,hc,hd,g⟩ := a
  exact ⟨c,d,hc,hd,fun u o t ht f => g u o t ht fun i hi =>
    ⟨(f i hi).1,(h i).trans (f i hi).2⟩⟩

lemma Dominates.eventually_le (h : Dominates w A) : ∀ᶠ i in cofinite, A i ≤ w i := by
  simpa using h 1 zero_lt_one

lemma Dominates.trans (h : Dominates w B) (b : Dominates B A) : Dominates w A := by
  intro M hm
  filter_upwards [b M hm,h.eventually_le] with _ ha hb using ha.trans hb

def mid (A w : I → ℝ) (i : I) := max (A i) (√(A i * w i))

lemma mid_ge (A w : I → ℝ) (i : I) : A i ≤ mid A w i := le_max_left _ _

theorem midway (h : Dominates w A) (a : ∀ i, 0 ≤ A i) (b : ∀ i, 0 ≤ w i) :
    Dominates (mid A w) A ∧ Dominates w (mid A w) := by
  constructor
  · intro M hm
    filter_upwards [h (M^2) (by positivity)] with i hi
    apply le_trans _ (le_max_right _ _)
    rw [Real.le_sqrt (mul_nonneg hm.le (a _)) (mul_nonneg (a _) (b _))]
    nlinarith [mul_le_mul_of_nonneg_left hi (a i)]
  · intro M hm
    filter_upwards [h M hm,h (M^2) (by positivity)] with i hi hj
    unfold mid
    rw [mul_max_of_nonneg _ _ hm.le]
    refine max_le hi ?_
    have u := mul_le_mul_of_nonneg_right hj (b i)
    have q := Real.sq_sqrt (mul_nonneg (a i) (b i))
    have v : (M*√(A i*w i))^2 ≤ (w i)^2 := by
      rw [mul_pow,q]
      nlinarith
    nlinarith [b i]

structure Spacing (A w : I → ℝ) where
  C : I → ℝ
  E : I → ℝ
  base : ∀ i, 1 ≤ A i
  step : ∀ i, A i ≤ C i
  copy : ∀ i, C i ≤ E i
  first : Dominates C A
  second : Dominates E C
  last : Dominates w E

namespace Spacing

def make (a : ∀ i, 1 ≤ A i) (b : ∀ i, 0 ≤ w i) (h : Dominates w A) : Spacing A w := by
  have u := midway h (fun i => zero_le_one.trans (a i)) b
  have v := midway u.2 (fun i => (zero_le_one.trans (a i)).trans (mid_ge A w i)) b
  exact ⟨_,_,a,mid_ge _ _,mid_ge _ _,u.1,v.1,v.2⟩

variable (g : Spacing A w)

lemma base_copy (i : I) : A i ≤ g.E i := (g.step i).trans (g.copy i)

lemma first_large (i : I) : 1 ≤ g.C i := (g.base i).trans (g.step i)

lemma copy_large (i : I) : 1 ≤ g.E i := (g.first_large i).trans (g.copy i)

def count (i : I) := ⌈exp (g.E i)⌉₊

lemma count_cost : Cost g.E (fun i => (g.count i : ℝ)) := by
  refine ⟨2,1,by norm_num,by norm_num,fun i => ?_⟩
  have n : (g.count i : ℝ) < exp (g.E i)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  rw [one_mul]
  linarith [Real.one_le_exp (zero_le_one.trans (g.copy_large i))]

theorem duplicated (h : Growth s A) (a : Proper A) :
    Growth (s ∘ (Copies.source (N := g.count))) (g.E ∘ Copies.source) ∧
    Proper (g.E ∘ (Copies.source (N := g.count))) := by
  exact ⟨Copies.growth (h.larger g.base_copy) (fun i => zero_le_one.trans (g.copy_large i))
    g.count_cost,Copies.proper (a.larger g.base_copy)⟩

lemma data {x : I → ℝ} (r : Rapid w x) :
    Rapid (g.E ∘ (Copies.source (N := g.count))) (x ∘ Copies.source) :=
  (r.relax g.last.eventually_le).copy _

include g in
/-- The inverse count pays for every fixed derivative of the transporting
velocity. The estimate is made before summation over original slots. -/
theorem speed {d K : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K)
    {v : I → ℝ} (h : ∀ i, v i ≤ K * exp (d*(g.C i+A i)) / g.count i) :
    Rapid A v := by
  apply velocity (E := g.E) (C := g.C) (d := d) hk
  · intro M hm
    filter_upwards [g.second (M+2*d) (by linarith)] with i hi
    linarith [mul_le_mul_of_nonneg_left (g.step i) hm.le,
      mul_le_mul_of_nonneg_left (g.step i) hd]
  · intro i
    have a : exp (g.E i) ≤ (g.count i : ℝ) := Nat.le_ceil _
    apply (h i).trans
    rw [add_comm (-g.E i),← sub_eq_add_neg,Real.exp_sub,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) a

/-- The prescribed initial compression is rounded down, and the
difference of less than one is absorbed by the placement weight. -/
def level (i : I) := ⌊w i - g.C i - g.E i⌋₊

def adjusted (i : I) := max (g.E i) (w i - g.C i - g.level i)

lemma round_bounds (i : I) : g.E i ≤ g.adjusted i ∧ g.adjusted i ≤ g.E i + 1 := by
  refine ⟨le_max_left _ _, max_le (by linarith) ?_⟩
  have b : w i - g.C i - g.E i < (g.level i : ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma exact : ∀ᶠ i in cofinite, 0 < g.level i ∧
    (g.level i : ℝ) + g.C i + g.adjusted i = w i := by
  filter_upwards [g.last 4 (by norm_num)] with i hi
  have big : 1 ≤ w i - g.C i - g.E i := by linarith [g.copy i,g.copy_large i]
  have v : (g.level i : ℝ) ≤ w i - g.C i - g.E i := Nat.floor_le (zero_le_one.trans big)
  refine ⟨Nat.floor_pos.mpr big,?_⟩
  rw [adjusted,max_eq_right (by linarith : g.E i ≤ w i - g.C i - g.level i)]
  ring

lemma adjusted_rates : Dominates g.adjusted g.C ∧ Dominates w g.adjusted := by
  constructor
  · intro M hm
    filter_upwards [g.second M hm] with i hi using hi.trans (g.round_bounds i).1
  · intro M hm
    filter_upwards [g.last (2*M) (by positivity)] with i hi
    have u : g.adjusted i ≤ 2*g.E i := by linarith [(g.round_bounds i).2,g.copy_large i]
    linarith [mul_le_mul_of_nonneg_left u hm.le]

lemma level_large : Dominates (fun i => (g.level i : ℝ)) g.adjusted := by
  intro M hm
  filter_upwards [g.adjusted_rates.2 (M+2) (by linarith),g.exact] with i hi e
  have b := (g.copy i).trans (g.round_bounds i).1
  linarith [e.2]

end Spacing

/-- Isotropic rescaling by ceiling(w) fixed-ratio changes uses only
exponentially many copies at the intermediate weight. -/
lemma contraction_cost (a : ∀ i, 1 ≤ A i) (b : ∀ i, 0 ≤ w i) :
    Cost (mid A w) (fun i => (⌈w i⌉₊ : ℝ)) := by
  refine ⟨3,1,by norm_num,by norm_num,?_⟩
  intro i
  have n := Nat.ceil_lt_add_one (b i)
  have p := Real.pow_div_factorial_le_exp (√(w i)) (Real.sqrt_nonneg _) 2
  rw [Real.sq_sqrt (b i)] at p
  norm_num at p
  have l : √(w i) ≤ mid A w i := le_trans
    (sqrt_le_sqrt (by nlinarith [b i,a i] : w i ≤ A i*w i)) (le_max_right _ _)
  rw [one_mul]
  linarith [Real.exp_le_exp.mpr l,Real.one_le_exp (Real.sqrt_nonneg (w i))]

end
end HaefligerThurston.Assembly.Rates
