import FactorRealMass
import TameLetters

/-! Same-order Sobolev bounds on the actual subgroup fixing the
complement of the radius-two ball. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid HaefligerThurston.Factor
open MeasureTheory Factor.Coordinates Factor.Concrete Metric
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
    {g h : Diff (Space I)} {n : ℕ}

def sob (n : ℕ) (g : Diff (Space I)) := total μ n (move g)

omit [μ.IsAddHaarMeasure] in
lemma sob_nn (n : ℕ) (g : Diff (Space I)) : 0 ≤ sob μ n g := total_nn ..

omit [μ.IsAddHaarMeasure] in
lemma sob_mono (g : Diff (Space I)) : Monotone (fun n => sob μ n g) :=
  fun _ _ h => Geometry.Data.total_mono μ h _

omit [μ.IsAddHaarMeasure] in
lemma sob_one (n : ℕ) : sob μ n 1 = 0 := mass_one μ n

def inBall (g : Diff (Space I)) := Inside g.val 2

omit [DecidableEq I] in
lemma inBall.mul (a : inBall g) (b : inBall h) : inBall (g*h) :=
  Inside.enlarge (Inside.mul a b) (max_le le_rfl le_rfl)

omit [DecidableEq I] in
lemma inBall.inv (a : inBall g) : inBall g⁻¹ := Inside.inv a

omit [DecidableEq I] in
lemma inBall.one : inBall (1 : Diff (Space I)) := fun _ _ => rfl

def supported (h : inBall g) : Disk (Space I) :=
  ⟨g,Inside.enlarge h (by norm_num)⟩

omit [DecidableEq I] in
lemma tight (h : inBall g) : Tight (supported h) :=
  fun x hx => sub_eq_zero.mpr (h x hx)

variable {μ} (c : Calculus μ)

omit [μ.IsAddHaarMeasure] in
set_option maxHeartbeats 700000 in
lemma inverse_sob (a : inBall g) (d : core I ≤ n) (u : c.W * sob μ (core I) g ≤ 1) :
    sob μ n g⁻¹ ≤ c.K n * sob μ n g :=
  c.inv n d (supported a) (tight a) u

omit [μ.IsAddHaarMeasure] in
set_option maxHeartbeats 700000 in
lemma mul_sob (a : inBall g) (b : inBall h) (d : core I ≤ n)
    (u : c.W * sob μ (core I) g ≤ 1) (v : c.W * sob μ (core I) h ≤ 1) :
    sob μ n (g*h) ≤ c.K n * (sob μ n g + sob μ n h) :=
  c.mul n d (supported a) (supported b) (tight a) (tight b) u v

variable (μ)
lemma sob_of_gauge (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ g : Diff (Space I), inBall g → sob μ n g ≤ C * gauge g n := by
  choose a ha h using order_of_gauge μ
  refine ⟨1 + ∑ i ∈ Finset.range (n+1), a i,?_,fun x hx => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (ha i))
  · rw [sob,total,add_mul,Finset.sum_mul]
    apply le_add_of_nonneg_of_le (by simpa using gauge_nn x n)
    apply Finset.sum_le_sum
    intro i hi
    exact (h i (supported hx)).trans (mul_le_mul_of_nonneg_left
      (gauge_mono x (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (zero_le_one.trans (ha i)))

variable [Nonempty I]
lemma gauge_of_sob {s : ℕ} (hs : Module.finrank ℝ (Space I)+2 ≤ 2*s) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : Diff (Space I), inBall g → gauge g n ≤ C * sob μ (s+n) g := by
  obtain ⟨C,hC,e⟩ := gauge_of_order μ hs n
  exact ⟨C,hC,fun g h => (e (supported h)).trans (mul_le_mul_of_nonneg_left
    (order_le_total μ le_rfl _) (zero_le_one.trans hC))⟩

end HaefligerThurston.Tame
