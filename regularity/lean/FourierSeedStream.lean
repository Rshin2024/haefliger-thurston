import FourierGaugeDiagram
/-!
# Simultaneous inputs and their normalized high-order starting values
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Seed
open Finsupp hiding some
open Wall Wall.Tuples.Tensor Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Classical
variable {ι : Type} [Fintype ι] {k n d p m r L : ℕ}
    {U : Set (Lifts ι)} {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    {T δ : ℝ}

open Filter Real Bootstrap.Diagonal
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {b : ℕ→ℕ} {z : ℕ→Normal (Actual ι)} {f : ℕ→Set (Lifts ι)} {cap : ℕ}

def Small (b : ℕ→ℕ) (f : ℕ→Set (Lifts ι)) :=
  ∀ r, ∀ M : ℝ, 0<M → ∀ᶠ j in atTop, ∀ g∈f j,
    torusGauge g r ≤ exp (-M*(b j:ℝ))

def value (U : Set (Lifts ι)) (r : ℕ) :=
  sSup (insert 0 ((fun f => torusGauge f r) '' U))

omit [DecidableEq ι] [Nonempty ι] in
lemma value_le (h : 0≤δ) (e : ∀ g∈U, torusGauge g r ≤ δ) :
    value U r ≤ δ := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨g,hg,rfl⟩)
  · exact h
  · exact e g hg

omit [DecidableEq ι] [Nonempty ι] in
lemma le_value (h : ∀ g∈U, torusGauge g r ≤ 1) {g : Lifts ι} (hg : g∈U) :
    torusGauge g r ≤ value U r := by
  unfold value;refine le_csSup ?_ (Set.mem_insert_of_mem _ ⟨g,hg,rfl⟩)
  refine ⟨1,?_⟩
  rintro _ (rfl|⟨f,hf,rfl⟩)
  · exact zero_le_one
  · exact h f hf

omit [DecidableEq ι] [Nonempty ι] in
lemma Small.fixed (h : Small b f) (r : ℕ) :
    ∀ᶠ j in atTop, ∀ g∈f j, torusGauge g r ≤ 1 := by
  filter_upwards [h r 1 zero_lt_one] with j e using
    fun g hg => (e g hg).trans (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)))

omit [DecidableEq ι] [Nonempty ι] in
lemma Small.rapid (h : Small b f) (M : ℝ) :
    ∀ᶠ j in atTop, value (f j) 1 ≤ exp (-M*(b j:ℝ)) := by
  filter_upwards [h 1 (max 1 M) (zero_lt_one.trans_le (le_max_left ..))] with j e
  exact (value_le (exp_pos _).le e).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right ..)) (Nat.cast_nonneg _)))

omit [DecidableEq ι] [Nonempty ι] in
lemma small_chart (hb : Tendsto b atTop atTop) (h : Small b f) :
    ∀ᶠ j in atTop, ∀ g∈f j, torusGauge g 1 ≤ 1/4 := by
  have e : Tendsto (fun i => (b i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  filter_upwards [h 1 1 zero_lt_one,(Real.tendsto_exp_neg_atTop_nhds_zero.comp e).eventually_le_const
    (by norm_num : (0:ℝ)<1/4)] with i u v
  intro g hg
  have d := u g hg
  rw [neg_one_mul] at d
  exact d.trans v

omit [DecidableEq ι] [Nonempty ι] in
lemma norm_fixed {y : ℕ→Col Unit (Actual ι)} (hb : Tendsto b atTop atTop) (h : Small b f)
    (a : ∀ j, Terms (centered (f j) d) m (y j)) (r : ℕ) :
    ∀ᶠ j in atTop, high (y j) r ≤ 1 := by
  filter_upwards [h.fixed r,small_chart hb h] with j e v
  exact high_le (y j) r zero_le_one (fun _ y => e _ (captured (a j) v y))

omit [DecidableEq ι] [Nonempty ι] in
lemma Centered.weaken {V : Set (Lifts ι)} (e : U⊆V) (h : centered U d y) :
    centered V d y := by
  obtain ⟨v,l,k,s,rfl⟩ := h
  exact ⟨v,l,k,fun _ p _ q => e (s _ p _ q),rfl⟩

end HaefligerThurston.Fourier.Tower.Seed
