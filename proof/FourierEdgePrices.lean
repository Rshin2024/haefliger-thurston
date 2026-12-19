import FourierEdgeCommutator
/-!
# One derivative envelope for the whole chosen word, with its exact order-dependent cutoffs
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

open Summation
open scoped commutatorElement
variable {J : ℕ} {P : Rapid.Estimate (Space ι) 1 J}
  {a : Block ι} {f : Rapid.Diff (Space ι)} {L : Word (Lifts ι)} {K : ℕ→ℝ}


def limits (K : ℕ→ℝ) : ℕ→ℝ
  | 0 => K 0
  | n+1 => min (limits K n) (K (n+1))

lemma positive_limits (h : ∀ r, 0<K r) (n : ℕ) : 0<limits K n := by
  induction n with
  | zero => exact h 0
  | succ n ih => rw [limits];exact lt_min ih (h _)

lemma affordable (h : δ≤limits K n) (e : r≤n) : δ≤K r := by
  induction n with
  | zero => exact Nat.eq_zero_of_le_zero e ▸ h
  | succ n ih =>
    rw [limits,le_min_iff] at h
    rcases Nat.eq_or_lt_of_le e with rfl|a
    · exact h.2
    exact ih h.1 (by omega)

def Through (K A B : ℕ→ℝ) (δ : ℝ) :=
  ∀ k, δ≤K k → ∀ n≤k, A n=B n

lemma capped (ha : NN A) (hd : 0<δ) (e : accepts K A δ E L) :
    ∃ B, NN B ∧ (∀ n, δ≤K n → B n=A n) ∧
       ∀ t∈L, Small E δ B t.1 ∧ Small E δ B t.2 := by
  have p (n) : ∃ c, 0≤c ∧ (δ≤K n → c=A n) ∧
      ∀ t∈L, torusGauge t.1 n≤δ*c ∧ torusGauge t.2 n≤δ*c := by
    by_cases h : δ≤K n
    · exact ⟨A n,ha _,fun _ => rfl,fun t ht =>
        ⟨(e t ht).1.2 n h,(e t ht).2.2 n h⟩⟩
    let f := fun t : Lifts ι × Lifts ι => max (torusGauge t.1 n) (torusGauge t.2 n)
    obtain ⟨a,p⟩ := (L.finite_toSet.image f).exists_le
    refine ⟨max 0 a / δ,by positivity,fun u => (h u).elim,fun t ht => ?_⟩
    rw [mul_div_cancel₀ _ hd.ne']
    exact max_le_iff.mp ((p _ ⟨t,ht,rfl⟩).trans (le_max_right ..))
  choose B b h u using p
  exact ⟨B,b,h,fun t ht => ⟨⟨(e t ht).1.1,fun n => (u n t ht).1⟩,
    ⟨(e t ht).2.1,fun n => (u n t ht).2⟩⟩⟩

def condition (K : ℕ→ℝ) (k n : ℕ) := limits K (n+1+k)

lemma agrees (e : ∀ n, δ≤K n → B n=A n) (k : ℕ) :
    Through (condition K k) (triCost (rates B k)) (triCost (rates A k)) δ := by
  intro r h n hn
  exact same_tri (fun i hi => same_rates (fun j hj =>
    e _ (affordable h (by omega))))

lemma ready_early (A : ℕ→ℝ) (hk : ∀ n, 0<K n) (k : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ B : ℕ→ℝ, NN B → (∀ n,δ≤K n → B n=A n) →
      Ready δ (rates B k) := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ limits K (1+k) := by
    simpa using paid 1 (positive_limits hk (1+k))
  filter_upwards [positive,unit,h,paid (rates A k 1) (by norm_num : (0:ℝ)<1/2),
    paid (mixCost 2 (rates A k) 1) (by norm_num : (0:ℝ)<1/2)] with δ hd hu he hl hw
  intro B hb v
  have e : rates B k 1=rates A k 1 :=
    same_rates (fun i h => v _ (affordable he h))
  refine ⟨rates_nn hb _,hd.le,hu,by rwa [e],?_⟩
  rwa [mixCost,e]


end HaefligerThurston.Fourier.Edge
