import FourierSeedMaximum
/-!
# All invariants at the initial measured seed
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

open Real
variable [DecidableEq ι] [Nonempty ι] {t : Bootstrap.Parameters} (Q : Round.Plan ι t)

lemma chart (h : 2≤T) : exp (-Q.α*T) ≤ 1/4 := by
  rw [neg_mul,exp_neg,one_div]
  exact inv_anti₀ (by norm_num)
    ((by nlinarith [Q.order] : 4 ≤ Q.α*T+1).trans (add_one_le_exp _))

omit [DecidableEq ι] [Nonempty ι] in
lemma tag (y : Col Unit (Actual ι)) (m : ℕ) : (↑(frame y m).kept : Set (frame y m).index) = Set.univ := by
  change (↑({()} : Finset Unit) : Set Unit) = Set.univ
  ext i
  exact iff_of_true (Finset.mem_singleton.mpr (Subsingleton.elim i ())) trivial

lemma initial (hd : 0<Q.d) (v : Terms (centered U Q.d) m y)
    (c : classes ((matrix (Actual ι)).d y)=0)
    (h : ∀ f∈U, torusGauge f 1 ≤ exp (-Q.α*T))
    (seed : Bootstrap.Seed t (Round.Frame ι))
    (a : seed.start=stage Q y m) (b : seed.T₀=T) :
    Q.live seed 0 seed.start := by
  have hu : ∀ f∈U, torusGauge f 1 ≤ 1/4 :=
    fun f hf => (h f hf).trans (chart Q (b ▸ seed.large))
  have hp := hd.trans Q.below
  change Round.Current _ _ _ _ _ _ _ _ _
  rw [a]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,le_rfl,?_,c,?_,measures _ _ _,?_⟩
  · exact Finset.mem_singleton.mpr rfl
  · exact fun _ => Nat.zero_le _
  · exact fun _ _ _ => AddSubgroup.zero_mem _
  · exact fun _ _ e => False.elim e
  · refine ⟨fun _ _ => hp,?_,fun _ _ => Terms.empty,fun _ _ => AddSubgroup.zero_mem _,?_,?_⟩
    · exact fun i _ t ht => False.elim (empty_pin i t ht)
    · exact fun i _ t ht => False.elim (empty_pin i t ht)
    · change ∀ f ∈ Round.relative (frame y m).X (↑(frame y m).kept), _
      rw [no_rel]
      exact fun _ e => False.elim e
  · exact (Finset.card_singleton _).le.trans (Nat.succ_pos _)
  · exact Nat.zero_le _
  · have h₀ := (plain hd v).enlarge (Nat.le_succ _)
    have h₁ : (↑({()} : Finset Unit) : Set Unit) = Set.univ := tag y m
    rw [←h₁] at h₀
    exact h₀
  · change ∀ f∈(frame y m).small, _
    rw [time_start,b,small];exact fun f e => h f (captured v hu e)
  · exact fun _ ht _ ha => (represented v hu ht ha).1

end HaefligerThurston.Fourier.Tower.Seed
