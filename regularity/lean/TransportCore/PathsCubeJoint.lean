import TransportCore.PathsCubeInterval

/-!
# Joint bounded-incidence position filling

Each nonzero label gets a private interval. Only positions already
present in the input can be shared between intervals. This proves the
ordered-simplex lemma also in degree zero with the augmentation.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Refinement Refinement.Tuples
open scoped Classical

variable {I X : Type} {P : List X → Prop} {n M w D : ℕ} {z : Raw X} {r : Budget X}

lemma Paid.nonzero_width (e : ListCost P r z) (h : z ≠ 0) : 1 ≤ r none := by
  induction e with
  | zero => exact (h rfl).elim
  | one _ => exact le_rfl
  | neg _ ih => exact ih (neg_ne_zero.mp h)
  | @add b c u v _ _ ih ik =>
    by_cases a : u=0
    · rw [a,zero_add] at h
      exact (ik h).trans (Nat.le_add_left _ _)
    exact (ih a).trans (Nat.le_add_right _ _)
  | raise _ le ih => exact (ih h).trans (le _)

namespace Cube
variable {S : Finset I} {b : I → Budget ℕ} {u : I → Raw ℕ}

def jointWidth (n M w D : ℕ) := w * width n M w D
def jointRange (n M w D : ℕ) := M+1+w*slots n M w D
def leftEnd (n M w D : ℕ) (S : Finset I) (i : I) := M+1+orderNo S i*slots n M w D

lemma income (a : (∑ i ∈ S, b i) ≤ allot w D) {i : I} (h : i ∈ S) : b i ≤ allot w D := by
  intro x
  have y := a x
  rw [Finset.sum_apply] at y
  exact (Finset.single_le_sum (f:=fun i => b i x) (fun _ _ => Nat.zero_le _) h).trans y

lemma labels_le (a : (∑ i ∈ S, b i) ≤ allot w D)
    (e : ∀ i ∈ S, ListCost (Source n M) (b i) (u i)) (v : ∀ i ∈ S, u i ≠ 0) :
    S.card ≤ w := by
  have x := a none
  rw [Finset.sum_apply] at x
  have t := Finset.sum_le_sum (s:=S) (fun i hi => (e i hi).nonzero_width (v i hi))
  rw [Finset.sum_const,smul_eq_mul,mul_one] at t
  exact t.trans x

lemma ends_le (a : S.card ≤ w) {i : I} (hi : i ∈ S) :
    leftEnd n M w D S i + slots n M w D ≤ jointRange n M w D := by
  rw [leftEnd,jointRange,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((orderNo_lt hi).trans_le a)) _

lemma disjoint {x : ℕ} {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (a : leftEnd n M w D S i ≤ x ∧ x < leftEnd n M w D S i + slots n M w D)
    (b : leftEnd n M w D S j ≤ x ∧ x < leftEnd n M w D S j + slots n M w D) : i=j := by
  apply orderNo_inj hi hj
  unfold leftEnd at a b
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · have y := Nat.mul_le_mul_right (slots n M w D) (Nat.succ_le_of_lt e)
    rw [Nat.succ_mul] at y;omega
  have y := Nat.mul_le_mul_right (slots n M w D) (Nat.succ_le_of_lt e)
  rw [Nat.succ_mul] at y;omega

lemma joint_bill (n M : ℕ) (a : (∑ i ∈ S, b i) ≤ allot w D) (l : S.card ≤ w) :
    (∑ i ∈ S, receipt n M w D (leftEnd n M w D S i) (b i)) ≤
      allot (jointWidth n M w D) (incidence n D) := by
  intro x
  rw [Finset.sum_apply]
  cases x with
  | none =>
    simp only [receipt,allot_width,Finset.sum_const,smul_eq_mul,jointWidth]
    exact Nat.mul_le_mul_right _ l
  | some x =>
    by_cases u : x ≤ M
    · have q := a (some x)
      rw [Finset.sum_apply,allot_fee] at q
      simp only [receipt,ite_eq_left u,allot_fee,← Finset.mul_sum]
      apply le_trans _ (Nat.le_add_right _ _)
      exact Nat.mul_le_mul_left _ (q.trans (by rw [Nat.succ_mul];exact Nat.le_add_left _ _))
    let P := fun i => leftEnd n M w D S i ≤ x ∧ x < leftEnd n M w D S i + slots n M w D
    change (∑ i ∈ S, receipt n M w D _ (b i) (some x)) ≤ incidence n D
    simp only [receipt,ite_eq_right u]
    change (∑ i ∈ S, if P i then incidence n D else 0) ≤ _
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    apply mul_le_of_le_one_left (Nat.zero_le _)
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,d⟩ := Finset.mem_filter.mp hj
    exact disjoint a c b d

theorem joint (a : (∑ i ∈ S, b i) ≤ allot w D)
    (e : ∀ i ∈ S, ListCost (Source n M) (b i) (u i)) (v : ∀ i ∈ S, u i ≠ 0)
    (c : ∀ i ∈ S, boundary ℕ (u i)=0) :
    ∃ (y : I → Raw ℕ) (r : I → Budget ℕ),
      (∀ i ∈ S, boundary ℕ (y i) = u i ∧
        ListCost (Source (n+1) (jointRange n M w D)) (r i) (y i)) ∧
      (∑ i ∈ S, r i) ≤ allot (jointWidth n M w D) (incidence n D) := by
  have h := labels_le a e v
  have z (i : I) (hi : i ∈ S) := private_interval (e i hi) (income a hi) (c i hi)
    (t:=leftEnd n M w D S i) (by unfold leftEnd;omega)
  choose! y p q using z
  refine ⟨y,fun i => receipt n M w D (leftEnd n M w D S i) (b i),?_,joint_bill n M a h⟩
  intro i hi
  exact ⟨p i hi,(q i hi).relax fun _ g => ⟨g.1,fun _ hx => (g.2 _ hx).trans (ends_le h hi)⟩⟩

end Cube
end FiniteOrderTools.Paths
