import FourierRoundGlobal
/-!
# One scalar estimate simultaneously closes both width bounds
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open Real
variable {t : Bootstrap.Parameters} {T : Bootstrap.Tower t}
    {W W₀ c : ℝ} {a G M E : ℕ}

def widthExponent (p a D : ℕ) := max (2^D) (globalPower p a D)

def widthCost (p D b : ℕ) (W W₀ c : ℝ) :=
  max 0 (max (reserve (2^D) b W)
    (max (log (2+globalConstant c p D b)/W₀) (globalSlope p b/W₀)))

def widthStep (T : Bootstrap.Tower t) (m : ℕ) :=
  t.d*T.w m+t.A*(1+T.h m)

structure Fits (T : Bootstrap.Tower t) (m L G : ℕ) (W W₀ : ℝ) : Prop where
  local_le : log (2+(L:ℝ))/W ≤ T.w m
  global_le : log (2+(G:ℝ))/W₀ ≤ T.w m
  ordered : L ≤ G

variable [DecidableEq ι] {z : Mix.Profile}

theorem recurrence (T : Bootstrap.Tower t) (m : ℕ) (u : Fits T m L G W W₀)
    (hw : 0<W) (hw₀ : 0<W₀) (hc : 0≤c)
    (hm : (M:ℝ) ≤ c*(1+G:ℝ)^a)
    (d : ((widthExponent p a D):ℝ) ≤ t.d)
    (cost : widthCost p D (slope ι n p z D) W W₀ c ≤ t.A) :
    let E := localWidth ι n p z D (T.H m) L
    log (2+(E:ℝ))/W ≤ widthStep T m ∧
    log (2+(globalWidth p M E:ℝ))/W₀ ≤ widthStep T m ∧ E≤globalWidth p M E := by
  have d₁ := (Nat.cast_le.mpr (le_max_left _ _)).trans d
  have d₂ := (Nat.cast_le.mpr (le_max_right _ _)).trans d
  have a₀ := (le_max_right _ _).trans cost
  have a₁ := (le_max_left _ _).trans a₀
  have a₂ := (le_max_right _ _).trans a₀
  refine ⟨recurring T m hw u.local_le d₁ a₁,?_,local_le _ _ _⟩
  have hv := polynomial ι n p z D (T.H m) L (T.H_ge m)
  have hh : fixed (2^D) (slope ι n p z D) * (1+L:ℝ)^(2^D) * (T.H m:ℝ)^slope ι n p z D ≤
      fixed (2^D) (slope ι n p z D) * (1+G:ℝ)^(2^D) * (T.H m:ℝ)^slope ι n p z D := by
    have u' := u.ordered
    unfold fixed
    gcongr
  have he := global_polynomial (T.H_ge m) hm (hv.trans hh) p
  have hg := Bootstrap.normalized_count (Nat.cast_nonneg _) (Nat.cast_nonneg _) (T.H_ge _)
    (by unfold globalConstant fixed;positivity) he hw₀ u.global_le
    ((le_max_left _ _).trans a₂) ((le_max_right _ _).trans a₂)
  exact hg.trans (add_le_add (mul_le_mul_of_nonneg_right d₂ (T.wnn _)) le_rfl)

omit [DecidableEq ι] in
lemma power_ge (p a D : ℕ) : 0≤(widthExponent p a D:ℝ) := Nat.cast_nonneg _

omit [DecidableEq ι] in
lemma cost_ge (p D b : ℕ) (W W₀ c : ℝ) : 0≤widthCost p D b W W₀ c := le_max_left _ _

end HaefligerThurston.Fourier.Tower.Round
