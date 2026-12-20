import FourierEdgeTriangle
/-!
# Explicit finite-depth derivative budgets for products and inverses
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

def grow (A : ℕ→ℝ) := (A ⊔ fee A) ⊔ Graph.mulCost A A

def rates (A : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0 => A
  | n+1 => grow (rates A n)

lemma mono (A : ℕ→ℝ) : Monotone (rates A) :=
  monotone_nat_of_le_succ fun n => by
    rw [rates]
    exact le_sup_left.trans le_sup_left

lemma le_rates (A : ℕ→ℝ) (n : ℕ) : A≤rates A n := mono A (Nat.zero_le n)

lemma rates_nn (ha : NN A) (n : ℕ) : NN (rates A n) :=
  fun i => (ha i).trans (le_rates A n i)

namespace Small

lemma id (ha : NN A) (hd : 0≤d) (E : Set (Graph.Ω ι)) :
    Small E d A 1 := ⟨Fixed.one _,Bound.one hd ha⟩

lemma step (u : Small E d A g) (hd : 0≤d) (e : A≤B) : Small E d B g :=
  ⟨u.region,u.bound.weaken hd e⟩

lemma forward (u : Small E d (rates A n) g) (hd : 0≤d) (e : n≤m) :
    Small E d (rates A m) g := u.step hd (mono _ e)

lemma invert (u : Small E d (rates A n) g) (ha : NN A) (hd : 0≤d) (hu : d≤1)
    (e : d*rates A n 1≤1/2) :
    Small E d (rates A (n+1)) g⁻¹ := by
  rw [rates]
  exact ⟨u.region.inv,(u.bound.inv (rates_nn ha n) hd hu e).weaken hd
    (le_sup_right.trans le_sup_left)⟩

lemma product (u : Small E d (rates A n) g) (v : Small E d (rates A n) h)
    (ha : NN A) (hd : 0≤d) (hu : d≤1) :
    Small E d (rates A (n+1)) (g*h) := by
  rw [rates]
  exact ⟨u.region.mul v.region,(u.bound.mul v.bound (rates_nn ha n) hu).weaken hd le_sup_right⟩

end Small

lemma Ready.less (l : Ready d B) (e : A≤B) : d*A 1≤1/2 :=
  (mul_le_mul_of_nonneg_left (e 1) l.lower).trans l.low

lemma same_fee (h : ∀ i≤n, A i=B i) : fee A n=fee B n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have e := ih (fun i e => h i (Nat.le_succ_of_le e))
    unfold fee at *
    simp only [ThinArray.Slit.Analysis.price,e,h _ le_rfl]

lemma same_grow (h : ∀ i≤n+1, A i=B i) : grow A n=grow B n := by
  have e := same_fee (n:=n) (fun i e => h i (Nat.le_succ_of_le e))
  simp only [grow,Pi.sup_apply,Graph.mulCost,e,h _ (Nat.le_succ n),h _ le_rfl]

lemma same_rates (h : ∀ i≤n+k, A i=B i) :
    rates A k n=rates B k n := by
  induction k generalizing n with
  | zero => exact h n le_rfl
  | succ k ih =>
    rw [rates,rates]
    exact same_grow (fun i e => ih (n:=i) (fun r hr => h r (by omega)))

lemma same_tri (h : ∀ i≤n+1, A i=B i) : triCost A n=triCost B n := by
  have e (k) (hk : k≤n+1) : mixCost 2 A k=mixCost 2 B k := by rw [mixCost,mixCost,h k hk]
  have f (k) (hk : k≤n+1) : fee (mixCost 2 A) k=fee (mixCost 2 B) k :=
    same_fee (fun i hi => e i (hi.trans hk))
  simp only [triCost,normalCost,Graph.mulCost,e _ (Nat.le_succ n),
    f _ (Nat.le_succ n),f _ le_rfl]


end HaefligerThurston.Fourier.Edge
