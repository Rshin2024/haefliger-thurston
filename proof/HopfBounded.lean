import HopfTrim
import HopfBCH

/-!
# Sparse BCH certificate for each precision

The recurrence prunes after each bracket and each Euler step. Every
remaining bracket tree has fewer than n leaves; ordered pairs of trees
are distinct, with nonzero coefficients.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Dynkin
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℚ A]
  {x y z w : A} {n m k : ℕ}


def boundedAd (n : ℕ) (s t : Combo) : ℕ → Terms
  | 0 => trimmed n (cross s t)
  | i+1 => trimmed n (cross s (nested (boundedAd n s t i)))

def boundedSeries (n r : ℕ) (s t : Combo) : ℕ → Terms
  | 0 => []
  | i+1 => boundedSeries n r s t i ++ times (cf (i+r)) (boundedAd n s t i)

def boundedStep (n m : ℕ) (s : Terms) : Terms :=
  trimmed n (divide (boundedSeries n 1 Xs Ys m ++
    times (-1) (boundedSeries n 2 (full s) (full (raised s)) m)))

def boundedBuild (n m : ℕ) : ℕ → Terms
  | 0 => []
  | i+1 => boundedStep n m (boundedBuild n m i)

def bounded (n : ℕ) := boundedBuild n (2*n+1) (n+1)

theorem bounded_sparse (n : ℕ) : Sparse n (bounded n) := by
  rw [bounded,boundedBuild,boundedStep]
  exact sparse_trimmed _ _

lemma quad_ad_bounded (hn : 2 < n) (s t : Combo) (i : ℕ) :
    quadratic (boundedAd n s t i) = quadratic (ad s t i) := by
  cases i with
  | zero => rw [boundedAd,quad_trim hn,ad]
  | succ i => rw [boundedAd,quad_trim hn,ad,quad_cross_right,quad_cross_right]

lemma quad_series_bounded (hn : 2 < n) (r : ℕ) (s t : Combo) (i : ℕ) :
    quadratic (boundedSeries n r s t i) = quadratic (series r s t i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [boundedSeries,series,quad_append,quad_append,quad_times,quad_times,ih,quad_ad_bounded hn]

theorem bounded_normalized (hn : 2 < n) : Normalized (bounded n) := by
  rw [Normalized,bounded,boundedBuild,boundedStep,quad_trim hn,quad_divide,
    quad_append,quad_times,quad_series_bounded hn,quad_series_bounded hn]
  have e := step_normalized (2*n) (boundedBuild n (2*n+1) n)
  rwa [Normalized,step,quad_divide,quad_append,quad_times] at e

lemma correction_ad_bounded (E : Euler x y n) (s t : Combo) (i : ℕ) :
    correction x y (boundedAd n s t i) = iter (eval x y s) (eval x y t) (i+1) := by
  induction i with
  | zero => rw [boundedAd,correction_trim E,correction_cross,iter,iter]
  | succ i ih =>
    rw [boundedAd,correction_trim E,correction_cross,eval_nested,ih,← iter]

lemma correction_series_bounded (E : Euler x y n) (r : ℕ) (s t : Combo) (i : ℕ) :
    correction x y (boundedSeries n r s t i) = tail r i (eval x y s) (eval x y t) := by
  induction i with
  | zero => simp [boundedSeries,correction,tail]
  | succ i ih =>
    rw [boundedSeries,correction_append,correction_times,correction_ad_bounded E,ih,
      tail,tail,Finset.sum_range_succ]

lemma bounded_equation (E : Euler x y n) (m : ℕ) (s : Terms) :
    E.D (law (boundedStep n m s) x y) =
      x+y+tail 1 m x y - tail 2 m (law s x y) (E.D (law s x y)) := by
  have e (ts : Terms) : law (trimmed n ts) x y = law ts x y := by
    rw [law,law,correction_trim E]
  rw [boundedStep,e,E.law_apply,E.law_apply,raise_divide,law,correction_append,
    correction_times,correction_series_bounded E,correction_series_bounded E,eval_full,eval_full]
  have hx : eval x y Xs = x := by simp [Xs,eval,Term.eval]
  have hy : eval x y Ys = y := by simp [Ys,eval,Term.eval]
  rw [hx,hy,neg_smul,one_smul,← add_assoc,sub_eq_add_neg]

theorem bounded_solve (E : Euler x y n) :
    exp (law (bounded n) x y) = exp x * exp y := by
  apply E.iterate_solve (by omega : 2*n ≤ 2*n+1+2)
    (fun i => law (boundedBuild n (2*n+1) i) x y) (fun i => depth_law _ _ _)
  intro i
  exact bounded_equation E _ _

theorem bounded_certificate (n : ℕ) : Evaluation.BCH n (bounded n) := by
  intro A _ _ x y h
  let E := taggedEuler (x:=x) (y:=y) (n:=n) h
  have hz : IsNilpotent (law (bounded n) (tagged x) (tagged y)) := ⟨n,E.nil (depth_law _ _ _)⟩
  have hx : IsNilpotent (tagged x) := ⟨n,E.nil (left_mem _ _)⟩
  have hy : IsNilpotent (tagged y) := ⟨n,E.nil (right_mem _ _)⟩
  have e := congrArg (atOne A) (bounded_solve E)
  rwa [map_exp hz,map_mul,map_exp hx,map_exp hy,atOne_law,atOne_tagged,atOne_tagged] at e

theorem sparse_bch (hn : 2 < n) :
    ∃ ts : Terms, Sparse n ts ∧ Normalized ts ∧ Evaluation.BCH n ts :=
  ⟨bounded n,bounded_sparse n,bounded_normalized hn,bounded_certificate n⟩

end HaefligerThurston.Hopf.Dynkin
