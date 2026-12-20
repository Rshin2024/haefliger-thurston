import FourierTowerBlocks
/-!
# The telescoping count of old elementary motions

The list may be arbitrarily ordered. A charged product counts at most
the sum of the two intervening degree drops at each age. Absolute
suprema of the spatial norms then sum against a geometric sequence.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real AffinePlot.Sheets Finset

abbrev Tagged (ι : Type) [Fintype ι] := ℕ × Lifts ι

variable {ι J : Type} [Fintype ι] {A B C r : ℕ} {d M : ℝ}

def ages (l : List (Tagged ι)) := l.map Prod.fst
def elements (l : List (Tagged ι)) := l.map Prod.snd
def Limited (A : ℕ) (l : List (Tagged ι)) := ∀ j, (ages l).count j ≤ A

structure Charge (C : ℕ) (u v : ℕ → ℕ) (l : List (Tagged ι)) : Prop where
  drop : ∀ j, v j ≤ u j
  count : ∀ j, (ages l).count j ≤ C*(u j-v j)

namespace Charge
variable {u v w : ℕ → ℕ} {l m : List (Tagged ι)}

lemma append (h : Charge C u v l) (g : Charge C v w m) : Charge C u w (l++m) := by
  refine ⟨fun j => (g.drop j).trans (h.drop j),fun j => ?_⟩
  rw [ages,List.map_append,List.count_append]
  apply (Nat.add_le_add (h.count j) (g.count j)).trans
  rw [←Nat.mul_add,show u j-v j+(v j-w j) = u j-w j by
    have := h.drop j;have := g.drop j;omega]

lemma limit (h : Charge C u v l) (a : ∀ j, u j ≤ B) : Limited (C*B) l :=
  fun j => (h.count j).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (a j)))

lemma keep_center {a : ℕ} (h : Charge C u v l)
    (old : ∀ j, j≠a → (ages m).count j=0)
    (fresh : (ages l).count a + (ages m).count a ≤ C*(u a-v a)) :
    Charge C u v (m++l) := by
  refine ⟨h.drop,fun j => ?_⟩
  rw [ages,List.map_append,List.count_append]
  change (ages m).count j + (ages l).count j ≤ _
  by_cases e : j=a
  · rw [e,add_comm];exact fresh
  · rw [old j e,zero_add];exact h.count j

end Charge

lemma counted (f : ℕ → ℝ) (l : List ℕ) (S : Finset ℕ) (h : ∀ j ∈ l, j ∈ S) :
    (l.map f).sum = ∑ j ∈ S, ((l.count j):ℝ)*f j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he := h a (List.mem_cons_self ..)
    rw [List.map_cons,List.sum_cons,ih (fun i hi => h _ (List.mem_cons_of_mem _ hi)),add_comm]
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    congr 1
    simp only [ite_mul,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul]
    exact (Finset.sum_ite_eq_of_mem S a f he).symm

lemma geometric_budget (l : List ℕ) (h : ∀ j, l.count j ≤ A)
    (hd : 0<d) (hm : 0≤M) :
    (l.map (fun j => M * exp (-d)^j)).sum ≤ (A:ℝ)*M*(1-exp (-d))⁻¹ := by
  have he := (exp_pos (-d)).le
  have hs := exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  rw [counted _ _ l.toFinset (fun j hj => List.mem_toFinset.mpr hj),←tsum_geometric_of_lt_one he hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one he hs).sum_le_tsum l.toFinset (fun _ _ => by positivity))
      (by positivity : 0≤(A:ℝ)*M))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro j _
  rw [mul_assoc (A:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h j)) (by positivity)

lemma Clock.stage_ge (c : Clock J) (ν : J) (i : ℕ) :
    c.first ν + i ≤ c.T (ν,i) := by
  induction i with
  | zero => rw [Nat.cast_zero,add_zero];exact (c.initial _).symm.le
  | succ i ih =>
    change c.first ν + ((i+1:ℕ):ℝ) ≤ c.T (succ (ν,i))
    rw [c.scale,Nat.cast_succ]
    linarith [c.large (ν,i),mul_le_mul_of_nonneg_right c.stretch (c.positive (ν,i)).le]

structure Aged (V : Row J → Set (Lifts ι)) (ν : J) (A : ℕ) (l : List (Tagged ι)) : Prop where
  limit : Limited A l
  source : ∀ e ∈ l, e.2 ∈ V (ν,e.1)

lemma Aged.budget {V : Row J → Set (Lifts ι)} {ν : J} {l : List (Tagged ι)}
    (h : Aged V ν A l) (c : Clock J) (hd : 0<d) (hm : 0≤M)
    (u : ∀ i, ∀ g ∈ V (ν,i), torusGauge g r ≤ M*exp (-d*c.T (ν,i))) :
    total r (elements l) ≤ (A:ℝ)*(M*exp (-d*c.first ν))*(1-exp (-d))⁻¹ := by
  apply le_trans _ (geometric_budget (ages l) h.limit hd
    (mul_nonneg hm (exp_pos (-d*c.first ν)).le))
  rw [total,elements,ages,List.map_map,List.map_map]
  apply List.sum_le_sum
  intro e he
  simp only [Function.comp_apply]
  apply (u _ _ (h.source e he)).trans
  rw [←exp_nat_mul,mul_assoc,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left (c.stage_ge ν e.1) hd.le])) hm

end HaefligerThurston.Fourier.Tower
