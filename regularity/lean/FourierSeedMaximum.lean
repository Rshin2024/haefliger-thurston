import FourierSeedSource
/-!
# Finite true high norms at the initial chart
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

lemma finite_entries (y : Col Unit (Actual ι)) : (Age.entries y).Finite := by
  have h := (pack y).support.finite_toSet.biUnion (fun t _ => (t.2.val.toFinset.finite_toSet))
  apply (h.image Mix.pick).subset
  rintro _ ⟨t,e,a,ha,rfl⟩
  exact ⟨a,Set.mem_iUnion₂_of_mem e (List.mem_toFinset.mpr ha),rfl⟩

lemma finite_ratios (y : Col Unit (Actual ι)) : (Age.ratios y).Finite := by
  have h := (finite_entries y).prod (finite_entries y)
  apply (h.image (fun x => x.1*x.2⁻¹)).subset
  rintro _ ⟨t,e,a,ha,b,hb,rfl⟩
  exact ⟨(Mix.pick a,Mix.pick b),⟨⟨t,e,a,ha,rfl⟩,⟨t,e,b,hb,rfl⟩⟩,rfl⟩

def values (y : Col Unit (Actual ι)) (r : ℕ) :=
  insert 0 ((fun f => torusGauge f r) '' (Age.entries y ∪ Age.ratios y))

def high (y : Col Unit (Actual ι)) (r : ℕ) := sSup (values y r)

lemma bounded (y : Col Unit (Actual ι)) (r : ℕ) : BddAbove (values y r) :=
  ((((finite_entries y).union (finite_ratios y)).image _).insert _).bddAbove

lemma high_nn (y : Col Unit (Actual ι)) (r : ℕ) : 0≤high y r :=
  le_csSup (bounded y r) (Set.mem_insert _ _)

lemma measures (y : Col Unit (Actual ι)) (m n : ℕ) :
    (frame y m).initial (high y) n := by
  rw [Round.Frame.initial,no_actors,small,Set.empty_union]
  exact fun f hf r _ => le_csSup (bounded y r) (Set.mem_insert_of_mem _ ⟨f,hf,rfl⟩)

lemma high_le (y : Col Unit (Actual ι)) (r : ℕ) (h : 0≤δ)
    (e : ∀ f∈Age.entries y ∪ Age.ratios y, torusGauge f r ≤ δ) :
    high y r ≤ δ := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨f,hf,rfl⟩)
  · exact h
  · exact e f hf

open Real
variable [DecidableEq ι] [Nonempty ι] {t : Bootstrap.Parameters} (Q : Round.Plan ι t)

def stage (y : Col Unit (Actual ι)) (m : ℕ) : Bootstrap.Stage (Round.Frame ι) where
  payload := frame y m
  M := high y
  w := (frame y m).footprint Q.W Q.W₀
  nn := high_nn y
  wnn := le_max_of_le_left (div_nonneg (log_nonneg
    (by linarith [Nat.cast_nonneg (α:=ℝ) (frame y m).localWidth])) Q.budget.width.le)

lemma width (y : Col Unit (Actual ι)) (m : ℕ)
    (a : log 2 ≤ Q.W*T) (b : log (2+((m+1:ℕ):ℝ)) ≤ Q.W₀*T) :
    (stage Q y m).w ≤ T := by
  apply max_le
  · apply (div_le_iff₀ Q.budget.width).mpr
    change log (2+(↑(0:ℕ):ℝ)) ≤ _
    rw [Nat.cast_zero,add_zero,mul_comm];exact a
  · exact (div_le_iff₀ Q.globalPos).mpr (b.trans_eq (mul_comm _ _))

end HaefligerThurston.Fourier.Tower.Seed
