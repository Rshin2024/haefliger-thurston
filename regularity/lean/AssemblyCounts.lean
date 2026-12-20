import AssemblyRates
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Order

/-!
# Address assignment and duplication of weighted slots

Sort by weight inside each outer row, breaking ties by a well-order.
The address spacing and growth follow from the finite sublevel sets.
The optional zero address is reserved for at most one slot in a row.
-/

namespace HaefligerThurston.Assembly.Rates
noncomputable section
open Real

variable {I S J : Type} {A : I → ℝ} {s : I → S} {u v : I → ℝ}

def Proper (A : I → ℝ) : Prop := ∀ t, {i | A i ≤ t}.Finite

def Cost (A u : I → ℝ) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ i, u i ≤ c * exp (d*A i)

namespace Cost

lemma constant (A : I → ℝ) (c : ℝ) (hc : 0 ≤ c) : Cost A (fun _ => c) :=
  ⟨c,0,hc,le_rfl,by simp⟩

lemma smaller (h : Cost A u) (e : ∀ i, v i ≤ u i) : Cost A v := by
  obtain ⟨c,d,a,b,k⟩ := h
  exact ⟨c,d,a,b,fun i => (e i).trans (k i)⟩

lemma copy (h : Cost A u) (f : J → I) : Cost (A ∘ f) (u ∘ f) := by
  obtain ⟨c,d,a,b,k⟩ := h
  exact ⟨c,d,a,b,fun i => k (f i)⟩

lemma add (h : Cost A u) (k : Cost A v) (a : ∀ i, 0 ≤ A i) :
    Cost A (fun i => u i + v i) := by
  obtain ⟨c,d,hc,hd,f⟩ := h
  obtain ⟨b,e,hb,he,g⟩ := k
  refine ⟨c+b,d+e,by positivity,by positivity,?_⟩
  intro i
  rw [add_mul]
  exact add_le_add ((f i).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) (a i))) hc))
    ((g i).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd) (a i))) hb))

lemma mul (h : Cost A u) (k : Cost A v) (b : ∀ i, 0 ≤ v i) :
    Cost A (fun i => u i * v i) := by
  obtain ⟨c,d,hc,hd,f⟩ := h
  obtain ⟨r,e,hr,he,g⟩ := k
  refine ⟨c*r,d+e,by positivity,by positivity,?_⟩
  intro i
  apply (mul_le_mul (f i) (g i) (b i) (by positivity)).trans
  rw [add_mul,exp_add]
  exact le_of_eq (by ring)

end Cost

namespace Numbering

def Before (A : I → ℝ) (i j : I) : Prop :=
  A i < A j ∨ A i = A j ∧ WellOrderingRel i j

lemma strict (A : I → ℝ) (i : I) : ¬Before A i i := by
  rintro (e|e)
  · exact lt_irrefl _ e
  · exact irrefl _ e.2

lemma lt_or_gt {i j : I} (h : i ≠ j) : Before A i j ∨ Before A j i := by
  rcases lt_trichotomy (A i) (A j) with a|a|a
  · exact .inl (.inl a)
  · rcases trichotomous (r := WellOrderingRel) i j with b|b|b
    · exact .inl (.inr ⟨a,b⟩)
    · exact (h b).elim
    · exact .inr (.inr ⟨a.symm,b⟩)
  · exact .inr (.inl a)

lemma preceding {i j k : I} (a : Before A i j) (b : Before A j k) : Before A i k := by
  rcases a with a|⟨a,u⟩ <;> rcases b with b|⟨b,v⟩
  · exact .inl (a.trans b)
  · exact .inl (a.trans_eq b)
  · exact .inl (a.trans_lt b)
  · exact .inr ⟨a.trans b,Trans.trans u v⟩

def earlier (s : I → S) (A : I → ℝ) (i : I) := {j | s j = s i ∧ Before A j i}

lemma le {i j : I} (h : j ∈ earlier s A i) : A j ≤ A i :=
  h.2.elim (fun e => e.le) (fun e => e.1.le)

lemma finite (h : Proper A) (s : I → S) (i : I) : (earlier s A i).Finite :=
  (h (A i)).subset fun _ h => le h

def rank (s : I → S) (A : I → ℝ) (i : I) := (earlier s A i).ncard

lemma increase (h : Proper A) {i j : I} (outer : s i = s j) (a : Before A i j) :
    rank s A i < rank s A j := by
  apply Set.ncard_lt_ncard _ (finite h s j)
  constructor
  · intro k v
    exact ⟨v.1.trans outer,preceding v.2 a⟩
  · intro u
    exact strict A i (u (show i ∈ earlier s A j from ⟨outer,a⟩)).2

open scoped Classical in
def code (s : I → S) (A : I → ℝ) (Z : Set I) (i : I) : ℕ :=
  if i ∈ Z then 0 else 10*(rank s A i+1)

lemma reserved {Z : Set I} {i : I} (hi : i ∈ Z) : code s A Z i = 0 := by simp [code,hi]

lemma multiple (s : I → S) (A : I → ℝ) (Z : Set I) (i : I) : 10 ∣ code s A Z i := by
  unfold code
  split <;> simp

lemma separated (h : Proper A) {Z : Set I} (one : Set.InjOn s Z)
    {i j : I} (outer : s i = s j) (e : i ≠ j) :
    code s A Z i + 10 ≤ code s A Z j ∨ code s A Z j + 10 ≤ code s A Z i := by
  unfold code
  split <;> split
  · rename_i hi hj
    exact (e (one hi hj outer)).elim
  · omega
  · omega
  · rcases lt_or_gt (A := A) e with a|a
    · have u := increase h outer a; omega
    · have u := increase h outer.symm a; omega

lemma cost (h : Proper A) (a : ∀ i, 0 ≤ A i) (g : Growth s A) (Z : Set I) :
    Cost A (fun i => (code s A Z i : ℝ)+2) := by
  obtain ⟨c,d,hc,hd,b⟩ := g
  refine ⟨10*c+12,d,by positivity,hd,?_⟩
  intro i
  have v : (rank s A i : ℝ) ≤ c * exp (d*A i) := by
    rw [rank,Set.ncard_eq_toFinset_card _ (finite h s i)]
    apply b _ (s i) _ (a i)
    intro j hj
    have t := (Set.Finite.mem_toFinset (finite h s i)).mp hj
    exact ⟨t.1,le t⟩
  have u := Real.one_le_exp (mul_nonneg hd (a i))
  have w : code s A Z i ≤ 10*(rank s A i+1) := by unfold code; split <;> omega
  have k : (code s A Z i : ℝ) ≤ 10*((rank s A i : ℝ)+1) := by exact_mod_cast w
  linarith

end Numbering

def Copies (N : I → ℕ) := {u : I × ℕ // u.2 ≤ N u.1}

namespace Copies

variable {N : I → ℕ}

def source (u : Copies N) := u.val.1

lemma growth (h : Growth s A) (a : ∀ i, 0 ≤ A i)
    (n : Cost A (fun i => (N i : ℝ))) :
    Growth (s ∘ (source (N := N))) (A ∘ (source (N := N))) := by
  classical
  obtain ⟨c,d,hc,hd,b⟩ := n.add (Cost.constant A 1 zero_le_one) a
  apply h.copies source _ (fun _ => le_rfl) hc hd
  intro u i t _ hu
  rcases u.eq_empty_or_nonempty with e|e
  · rw [e,Finset.card_empty,Nat.cast_zero]
    positivity
  obtain ⟨j,hj⟩ := e
  have bnd : A i ≤ t := by rw [← (hu j hj).1]; exact (hu j hj).2
  have bound : u.card ≤ N i+1 := by
    rw [← Finset.card_range (N i+1)]
    apply Finset.card_le_card_of_injOn (fun z => z.val.2)
    · intro z hz
      rw [Finset.mem_coe,Finset.mem_range,← (hu z hz).1]
      exact Nat.lt_succ_of_le z.property
    · intro x hx y hy e
      exact Subtype.ext (Prod.ext ((hu _ hx).1.trans (hu _ hy).1.symm) e)
  have k : (u.card : ℝ) ≤ (N i : ℝ)+1 := by exact_mod_cast bound
  exact k.trans ((b i).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bnd hd)) hc))

lemma proper (h : Proper A) : Proper (A ∘ (source (N := N))) := by
  intro t
  let s := {i | A i ≤ t}
  have f (i : I) : {z : Copies N | z.source = i}.Finite := by
    apply Set.Finite.of_finite_image (f := fun z : Copies N => z.val.2)
    · refine (Set.finite_Iic (N i)).subset ?_
      rintro j ⟨z,hz,rfl⟩
      rw [Set.mem_Iic,← show z.source = i from hz]
      exact z.property
    · intro x hx y hy e
      exact Subtype.ext (Prod.ext (Eq.trans hx (Eq.symm hy)) e)
  refine ((show s.Finite from h t).biUnion (fun i _ => f i)).subset ?_
  intro z hz
  exact Set.mem_iUnion_of_mem z.source (Set.mem_iUnion_of_mem hz rfl)

end Copies

end
end HaefligerThurston.Assembly.Rates
