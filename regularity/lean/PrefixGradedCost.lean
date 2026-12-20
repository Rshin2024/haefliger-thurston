import PrefixFourierScalar
/-!
# Uniform polynomial estimates across all clocks and nominal radii

The argument works over any family of simultaneous inputs parametrized
by P. Choosing P to be the type of all admissible tuples will give one
exponent independent of the clock, the radius and the actual maps.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open MeasureTheory Smooth Phase Torus Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

structure Parameters (P ι : Type) [Fintype ι] (N : ℕ) where
  t : P → ℝ
  H : P → ℝ
  h : P → ℝ
  R : P → ℝ
  sym : P → Set (Space ι)
  hN : 2 ≤ N
  pos : ∀ p, 0<t p
  unit : ∀ p, t p≤1
  inner : ∀ p, 1≤h p
  outer : ∀ p, h p≤H p
  allowance : ∀ p, H p≤R p
  large : ∀ p, 2≤R p

variable {P ι : Type} [Fintype ι] {N : ℕ} {s : Parameters P ι N}
    {A B : P → ℝ}

namespace Parameters
lemma big (s : Parameters P ι N) (p) : 1 ≤ s.R p := by linarith [s.large p]
lemma posR (s : Parameters P ι N) (p) : 0 < s.R p := zero_lt_one.trans_le (s.big p)
lemma bigH (s : Parameters P ι N) (p) : 1 ≤ s.H p := (s.inner p).trans (s.outer p)
lemma posH (s : Parameters P ι N) (p) : 0 < s.H p := zero_lt_one.trans_le (s.bigH p)
end Parameters

structure Cost (s : Parameters P ι N) (A : P → ℝ) : Prop where
  nn : ∀ p, 0 ≤ A p
  bound : ∃ n : ℕ, ∀ p, A p ≤ (s.R p)^n

namespace Cost

lemma const (s : Parameters P ι N) {a : ℝ} (ha : 0 ≤ a) : Cost s (fun _ => a) := by
  obtain ⟨n,_,hn⟩ := exists_nat_pow_near (le_max_left 1 a) (by norm_num : (1:ℝ)<2)
  exact ⟨fun _ => ha,n+1,fun p => (le_max_right _ _).trans
    (hn.le.trans (pow_le_pow_left₀ (by norm_num) (s.large p) _))⟩

lemma allowance (s : Parameters P ι N) : Cost s s.R :=
  ⟨fun p => (s.posR p).le,1,fun _ => (pow_one _).symm.le⟩

lemma radius (s : Parameters P ι N) : Cost s s.H :=
  ⟨fun p => (s.posH p).le,1,fun p => (s.allowance p).trans_eq (pow_one _).symm⟩

lemma clock (s : Parameters P ι N) : Cost s s.t :=
  ⟨fun p => (s.pos p).le,0,fun p => (s.unit p).trans_eq (pow_zero _).symm⟩

lemma mul (a : Cost s A) (b : Cost s B) : Cost s (fun p => A p * B p) := by
  obtain ⟨m,hm⟩ := a.bound
  obtain ⟨n,hn⟩ := b.bound
  refine ⟨fun p => mul_nonneg (a.nn p) (b.nn p),m+n,fun p => ?_⟩
  rw [pow_add]
  exact mul_le_mul (hm p) (hn p) (b.nn p) (pow_nonneg (s.posR p).le m)

lemma pow (a : Cost s A) (n : ℕ) : Cost s (fun p => A p ^ n) := by
  obtain ⟨k,hk⟩ := a.bound
  exact ⟨fun p => pow_nonneg (a.nn p) n,k*n,fun p =>
    (pow_le_pow_left₀ (a.nn p) (hk p) n).trans_eq (pow_mul ..).symm⟩

lemma add (a : Cost s A) (b : Cost s B) : Cost s (fun p => A p + B p) := by
  obtain ⟨m,hm⟩ := a.bound
  obtain ⟨n,hn⟩ := b.bound
  refine ⟨fun p => add_nonneg (a.nn p) (b.nn p),m+n+1,fun p => ?_⟩
  apply (add_le_add ((hm p).trans (pow_le_pow_right₀ (s.big p) (Nat.le_add_right m n)))
    ((hn p).trans (pow_le_pow_right₀ (s.big p) (Nat.le_add_left n m)))).trans
  rw [←two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (s.large p) (pow_nonneg (s.posR p).le _)

lemma sum {α : Type} (S : Finset α) {v : α → P → ℝ} (hv : ∀ i ∈ S, Cost s (v i)) :
    Cost s (fun p => ∑ i ∈ S, v i p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const s (le_refl (0:ℝ))
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hv i (mem_insert_self ..)).add (ih fun j hj => hv j (mem_insert_of_mem hj))

lemma common {α : Type} {Q : α → (P → ℝ) → Prop}
    (S : Finset α) (h : ∀ a ∈ S, ∃ B, Cost s B ∧ Q a B)
    (mono : ∀ a ∈ S, ∀ B C, Q a B → (∀ p, B p ≤ C p) → Q a C) :
    ∃ C, Cost s C ∧ ∀ a ∈ S, Q a C := by
  classical
  choose! v hv hw using h
  refine ⟨_,sum S hv,fun a ha => mono a ha _ _ (hw a ha) ?_⟩
  intro p
  exact Finset.single_le_sum (fun i hi => (hv i hi).nn p) ha

end Cost

def count (ι : Type) [Fintype ι] (L : ℝ) := (3*(L+1))^Fintype.card ι

lemma count_nn (ι : Type) [Fintype ι] {L : ℝ} (hl : 0 ≤ L) : 0 ≤ count ι L := by
  unfold count;positivity

lemma count_cost (s : Parameters P ι N) (a : ℕ) :
    Cost s (fun p => count ι (a*s.H p)) :=
  ((Cost.const s (by norm_num : (0:ℝ) ≤ 3)).mul
    (((Cost.const s (Nat.cast_nonneg a)).mul (Cost.radius s)).add (Cost.const s zero_le_one))).pow _

lemma slope_cost (s : Parameters P ι N) (a : ℕ) :
    Cost s (fun p => slope ι (a*s.H p)) :=
  (Cost.const s (by positivity : 0 ≤ 2*Real.pi)).mul
    ((Cost.const s (Nat.cast_nonneg (Fintype.card ι))).mul
      ((Cost.const s (Nat.cast_nonneg a)).mul (Cost.radius s)))

lemma cardinal (ι : Type) [Fintype ι] [DecidableEq ι] {L : ℝ} (hl : 0 ≤ L) :
    ((box ι L).card:ℝ) ≤ count ι L := by
  have e : box ι L ⊆ box ι (L+1) := fun k hk => (box_iff (by positivity)).mpr
    (((box_iff hl).mp hk).trans (le_add_of_nonneg_right zero_le_one))
  exact (Nat.cast_le.mpr (Finset.card_le_card e)).trans (count_box ι (by linarith))

end HaefligerThurston.Prefix.Graded
