import EvaluationPostStage
import TameSobolev
/-!
# Paying the embedding offset in the convolution before applying Sobolev norms

The input envelope M is only consulted in orders n ≥ nMin. The gauge
test at order n−nMin is supplied by a Sobolev bound at order n. Converting
the smoothed output back to a Sobolev bound costs no derivative.
-/
noncomputable section
namespace HaefligerThurston.Post
open Width Smooth Rapid MeasureTheory Tame
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {nMin r i N J : ℕ} {σ : Param} {M : ℕ → ℝ} {x y g : GroupOf ι}

def outer (i : ℕ) := (stageRadius i).val + 4*(stageWidth i).val

structure Budget where
  L : ℕ
  J : ℕ
  P : ℕ
  D : ℝ
  C : ℕ → ℝ
  Jpos : 1 ≤ J
  Done : 1 ≤ D
  Cone : ∀ n, 1 ≤ C n

def Admitted (μ : Measure (Space ι)) (nMin L i : ℕ) (σ : ℝ) (M : ℕ → ℝ) (g : GroupOf ι) :=
  Inside g.val (stageRadius i).val ∧ gauge g L ≤ σ^20 ∧
    ∀ n, nMin ≤ n → sob μ n g ≤ M n

def Budget.high (b : Budget) (μ : Measure (Space ι)) (nMin i : ℕ)
    (σ : ℝ) (M : ℕ → ℝ) (g : GroupOf ι) :=
  ∀ n, nMin ≤ n → sob μ n g ≤ b.C n ^ (i+1) * σ⁻¹^b.P * (1+M n)

def Budget.base (b : Budget) (μ : Measure (Space ι)) (nMin r i : ℕ)
    (σ : ℝ) (M : ℕ → ℝ) (g : GroupOf ι) :=
  Inside g.val (outer i) ∧ gauge g (r+1) ≤ σ^2 ∧ b.high μ nMin i σ M g

def Budget.tiny (b : Budget) (μ : Measure (Space ι)) (nMin r N i : ℕ)
    (σ : ℝ) (M : ℕ → ℝ) (g : GroupOf ι) :=
  (Inside g.val (outer i) ∧ gauge g r ≤ σ^(4*(N-1))) ∧
    Hopf.Rewrite.Bounded (b.base μ nMin r i σ M) b.J g

variable (μ : Measure (Space ι))

structure Comparison (μ : Measure (Space ι)) (nMin : ℕ) where
  input : ℕ → ℝ
  output : ℕ → ℝ
  in_ge : ∀ n, 1 ≤ input n
  out_ge : ∀ n, 1 ≤ output n
  to_gauge : ∀ n, nMin ≤ n → ∀ g, Tame.inBall g → gauge g (n-nMin) ≤ input n * sob μ n g
  to_sob : ∀ n g, Tame.inBall g → sob μ n g ≤ output n * gauge g n

theorem comparison [μ.IsAddHaarMeasure]
    (hmin : Module.finrank ℝ (Space ι)+2 ≤ 2*nMin) :
    Nonempty (Comparison μ nMin) := by
  choose a ha e using Tame.gauge_of_sob μ hmin
  choose b hb q using Tame.sob_of_gauge μ
  refine ⟨fun n => a (n-nMin),b,fun _ => ha _,hb,?_,q⟩
  intro n hn g hg
  simpa only [Nat.add_sub_of_le hn] using e (n-nMin) g hg

variable {μ}
namespace Comparison
variable (c : Comparison μ nMin)

def adapted (M : ℕ → ℝ) (n : ℕ) := 1 + c.input n * M n

def configure (q : Gate r) (f : Envelope) {J : ℕ} (hJ : 1 ≤ J) : Budget where
  L := q.L
  J := J
  P := 4*f.P
  D := q.scale
  C n := (c.output n * (1 + f.C n) * (1 + c.input n)) * 2^(6*f.A n)
  Jpos := hJ
  Done := q.scale_one
  Cone n :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (c.out_ge n) (le_add_of_nonneg_right (f.nn n)))
        (le_add_of_nonneg_right (zero_le_one.trans (c.in_ge n))))
      (one_le_pow₀ (by norm_num))

omit [Nonempty ι] in
lemma intermediate {L : ℕ} (hm : ∀ n, 0 ≤ M n)
    (h : Admitted μ nMin L i σ.val M g) (n : ℕ) :
    gauge g (n-nMin) ≤ c.adapted M n := by
  unfold adapted
  by_cases hn : nMin ≤ n
  · have hb : Tame.inBall g := inside_enlarge h.1 (stageRadius i).property.2
    exact (c.to_gauge n hn g hb).trans ((mul_le_mul_of_nonneg_left (h.2.2 n hn)
      (zero_le_one.trans (c.in_ge n))).trans (le_add_of_nonneg_left zero_le_one))
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)]
    apply (gauge_mono g (Nat.zero_le L)).trans (h.2.1.trans ?_)
    exact (pow_le_one₀ σ.property.1.le σ.property.2).trans
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (c.in_ge n)) (hm n)))

omit [Nonempty ι] in
lemma inputs {L : ℕ} (hm : ∀ n, 0 ≤ M n)
    (hx : Admitted μ nMin L i σ.val M x) (hy : Admitted μ nMin L i σ.val M y) :
    Inputs (stageRadius i) (fourth σ) L nMin (c.adapted M) x y := by
  refine ⟨hx.1,hy.1,?_,?_,fun n => ⟨c.intermediate hm hx n,c.intermediate hm hy n⟩⟩
  · rw [low_fourth];exact hx.2.1
  · rw [low_fourth];exact hy.2.1

omit [Nonempty ι] in
lemma original (q : Gate r) (f : Envelope) (hj : 1 ≤ J)
    (hm : ∀ n, 0 ≤ M n) (h : Admitted μ nMin q.L i σ.val M g) :
    (c.configure q f hj).high μ nMin i σ.val M g := by
  intro n hn
  have ha := one_le_pow₀ ((c.configure q f hj).Cone n) (n:=i+1)
  have hb := one_le_pow₀ (Evaluation.Cheap.width σ) (n:=(c.configure q f hj).P)
  exact (h.2.2 n hn).trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (add_nonneg zero_le_one (hm n)) (one_le_mul_of_one_le_of_one_le ha hb)))

end Comparison
end HaefligerThurston.Post
