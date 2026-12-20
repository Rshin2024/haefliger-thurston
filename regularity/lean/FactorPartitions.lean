import FactorHolder
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Isolating the two extreme Faà di Bruno partitions

All other ordered partitions have precisely the derivative budget used by
the lower-product estimate. First derivatives are excluded from its index.
-/

namespace HaefligerThurston.Factor.Partitions
open OrderedFinpartition
variable {r : ℕ}

def whole (r : ℕ) (hr : 0 < r) : OrderedFinpartition r where
  length := 1
  partSize _ := r
  partSize_pos _ := hr
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint i _ j _ h := (h (Subsingleton.elim i j)).elim
  cover x := ⟨0,x,rfl⟩

lemma total (c : OrderedFinpartition r) : (∑ i, c.partSize i) = r := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr c.equivSigma

lemma drop (c : OrderedFinpartition r) :
    (∑ i, (c.partSize i - 1)) + c.length = r := by
  have h : ∑ i, ((c.partSize i - 1) + 1) = r :=
    (Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (c.partSize_pos i))).trans (total c)
  simpa [Finset.sum_add_distrib] using h

lemma atomic_unique (c : OrderedFinpartition r) (hc : c.length = r) : c = atomic r := by
  have he : ∀ i, c.partSize i = 1 := by
    have hh : ∑ _i : Fin c.length, (1:ℕ) = ∑ i, c.partSize i := by simp [total,hc]
    have h := (Finset.sum_eq_sum_iff_of_le (fun i _ => c.partSize_pos i)).mp hh
    exact fun i => (h i (Finset.mem_univ _)).symm
  rcases c with ⟨l,d,hpos,emb,hmono,hparts,hdis,hcover⟩
  change l = r at hc
  subst l
  change ∀ i, d i = 1 at he
  obtain rfl : d = fun _ => 1 := funext he
  have h : StrictMono (fun i => emb i 0) := hparts
  have hemb : emb = fun i _ => i := by
    funext i j
    rw [Subsingleton.elim j 0]
    exact congrFun h.eq_id i
  exact OrderedFinpartition.ext rfl HEq.rfl (heq_of_eq hemb)

lemma whole_unique (hr : 0 < r) (c : OrderedFinpartition r) (hc : c.length = 1) :
    c = whole r hr := by
  have he := total c
  rcases c with ⟨l,d,hpos,emb,hmono,hparts,hdis,hcover⟩
  change l = 1 at hc
  subst l
  change ∑ i : Fin 1, d i = r at he
  have he' : d 0 = r := by simpa using he
  obtain rfl : d = fun _ => r := funext fun i => by rw [Subsingleton.elim i 0,he']
  have hemb : emb = fun _ => id := funext fun i => (hmono i).eq_id
  exact OrderedFinpartition.ext rfl HEq.rfl (heq_of_eq hemb)

noncomputable def middle (hr : 1 < r) :=
  ((Finset.univ : Finset (OrderedFinpartition r)).erase (atomic r)).erase (whole r (by omega))

lemma middle_orders {hr : 1 < r} {c : OrderedFinpartition r} (hc : c ∈ middle hr) :
    2 ≤ c.length ∧ c.length ≤ r-1 ∧ ∀ i, c.partSize i ≤ r-1 := by
  obtain ⟨hw,h⟩ := Finset.mem_erase.mp hc
  have ha := (Finset.mem_erase.mp h).1
  have h1 : c.length ≠ 1 := fun h => hw (whole_unique _ _ h)
  have h2 : c.length ≠ r := fun h => ha (atomic_unique _ h)
  have h3 := c.length_pos (by omega)
  have h4 := c.length_le
  refine ⟨by omega,by omega,?_⟩
  intro i
  have hs := Finset.single_le_sum (f := fun j => c.partSize j-1)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have := drop c
  omega

abbrev Active (c : OrderedFinpartition r) := {i : Fin c.length // 1 < c.partSize i}

def order (c : OrderedFinpartition r) : Option (Active c) → ℕ
  | none => c.length
  | some i => c.partSize i.val

lemma budget (hr : 0 < r) (c : OrderedFinpartition r) :
    ∑ i, (order c i - 1) = r - 1 := by
  have hh := Fintype.sum_subtype_add_sum_subtype
    (fun i => 1 < c.partSize i) (fun i => c.partSize i - 1)
  have hz : ∑ i : {i // ¬ 1 < c.partSize i}, (c.partSize i.val - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have := i.property
    omega
  rw [hz,add_zero] at hh
  rw [Fintype.sum_option]
  simp only [order]
  rw [hh]
  have := c.length_pos hr
  have := drop c
  omega

theorem middle_budget {hr : 1 < r} {c : OrderedFinpartition r} (hc : c ∈ middle hr) :
    (∀ i, 2 ≤ order c i) ∧ (∀ i, order c i ≤ r-1) ∧
      (∑ i, (order c i - 1) = r-1) ∧ (∑ i, (order c i - 2) ≤ r-3) := by
  obtain ⟨ha,hb,hd⟩ := middle_orders hc
  have hl : ∀ i, 2 ≤ order c i := by
    rintro (_|i)
    · exact ha
    · exact i.property
  have hu : ∀ i, order c i ≤ r-1 := by
    rintro (_|i)
    · exact hb
    · exact hd _
  have he := budget (by omega) c
  exact ⟨hl,hu,he,lower_count r _ hl hu he.le⟩

end HaefligerThurston.Factor.Partitions
