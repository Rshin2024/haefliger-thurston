import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The analytic summation estimate in the position charts

The index types can be arbitrary. Counting and decay are stated with
one pair of constants for all outer indices. Finitely many exceptional
slots are allowed in changing from a witness to an address weight.
-/

namespace HaefligerThurston.Assembly.Rates
noncomputable section
open Filter Real

variable {I J S : Type} {A B x y : I → ℝ} {s : I → S} {L : S → ℝ}

/-- An upper bound, used with nonnegative seminorms. -/
def Rapid (A x : I → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, x i ≤ C * exp (-M*A i)

theorem eventual {M C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in cofinite, x i ≤ C * exp (-M*A i)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, x i ≤ D * exp (-M*A i) := by
  obtain ⟨D,hd⟩ := ((eventually_cofinite.mp h).image (fun i => x i / exp (-M*A i))).exists_le
  refine ⟨max D C,hc.trans (le_max_right _ _),fun i => ?_⟩
  by_cases v : x i ≤ C * exp (-M*A i)
  · exact v.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  · apply (div_le_iff₀ (exp_pos _)).mp
    exact (hd _ ⟨i,v,rfl⟩).trans (le_max_left _ _)

lemma Rapid.relax (h : Rapid B x) (e : ∀ᶠ i in cofinite, A i ≤ B i) : Rapid A x := by
  intro M hm
  obtain ⟨C,hc,u⟩ := h M hm
  apply eventual hc
  filter_upwards [e] with i hi
  exact (u i).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr hm.le))) hc)

lemma Rapid.smaller (h : Rapid A x) (e : ∀ i, y i ≤ x i) : Rapid A y := by
  intro M hm
  obtain ⟨c,hc,b⟩ := h M hm
  exact ⟨c,hc,fun i => (e i).trans (b i)⟩

lemma Rapid.copy (h : Rapid A x) (f : J → I) : Rapid (A ∘ f) (x ∘ f) := by
  intro M hm
  obtain ⟨c,hc,b⟩ := h M hm
  exact ⟨c,hc,fun i => b (f i)⟩

/-- A fixed-order exponential loss, including a chart and its inverse. -/
lemma Rapid.cost (h : Rapid A x) {K d : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ d)
    (e : ∀ i, y i ≤ K * exp (d*A i) * x i) : Rapid A y := by
  intro M hm
  obtain ⟨c,hc,b⟩ := h (M+d) (by linarith)
  refine ⟨K*c,mul_nonneg hk hc,fun i => ?_⟩
  calc
    _ ≤ K * exp (d*A i) * (c * exp (-(M+d)*A i)) :=
      (e i).trans (mul_le_mul_of_nonneg_left (b i) (by positivity))
    _ = K*c * (exp (d*A i) * exp (-(M+d)*A i)) := by ring
    _ = _ := by rw [← exp_add]; ring_nf

/-- The track velocity has size exp(-E + O(C+A)). -/
lemma velocity {C E : I → ℝ} {K d : ℝ} (hk : 0 ≤ K)
    (wide : ∀ M : ℝ, 0 < M → ∀ᶠ i in cofinite, M*A i + d*(C i + A i) ≤ E i)
    (e : ∀ i, x i ≤ K * exp (-E i + d*(C i + A i))) : Rapid A x := by
  intro M hm
  apply eventual hk
  filter_upwards [wide M hm] with i hi
  exact (e i).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hk)

def Growth (s : I → S) (A : I → ℝ) : Prop :=
  ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ u : Finset I, ∀ a t, 0 ≤ t →
    (∀ i ∈ u, s i = a ∧ A i ≤ t) → (u.card : ℝ) ≤ c * exp (d*t)

namespace Growth

/-- Taking a family of finitely many copies per old slot. Counts and
weights can grow with the slot. Only the logarithm of the multiplicity
needs to be controlled by the new weight. -/
theorem copies (h : Growth s A) (f : J → I) (B : J → ℝ) (b : ∀ j, A (f j) ≤ B j)
    {K d : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ d)
    (mult : ∀ u : Finset J, ∀ i t, 0 ≤ t →
      (∀ j ∈ u, f j = i ∧ B j ≤ t) → (u.card : ℝ) ≤ K * exp (d*t)) :
    Growth (s ∘ f) B := by
  classical
  obtain ⟨c,e,hc,he,g⟩ := h
  refine ⟨c*K,e+d,mul_nonneg hc hk,add_nonneg he hd,?_⟩
  intro u a t ht h
  have base : ((u.image f).card : ℝ) ≤ c * exp (e*t) := by
    apply g _ _ _ ht
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨(h j hj).1,(b j).trans (h j hj).2⟩
  have split := Finset.card_eq_sum_card_fiberwise
    (show Set.MapsTo f (↑u) ↑(u.image f) from fun _ hi => Finset.mem_image_of_mem _ hi)
  rw [split,Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ u.image f, K * exp (d*t) := by
      apply Finset.sum_le_sum
      intro i _
      apply mult _ i _ ht
      intro j hj
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hj
      exact ⟨b,(h j a).2⟩
    _ = ((u.image f).card : ℝ)*(K * exp (d*t)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (c * exp (e*t))*(K * exp (d*t)) := mul_le_mul_of_nonneg_right base (by positivity)
    _ = _ := by rw [add_mul,exp_add]; ring

/-- A finite partial-sum estimate with a constant independent of the
outer index. The geometric series comes from unit weight intervals. -/
theorem estimates (h : Growth s A) (a : ∀ i, 0 ≤ A i) (floor : ∀ i, L (s i) ≤ A i)
    (r : Rapid A x) (M : ℝ) (hm : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o : S, ∀ u : Finset I, (∀ i ∈ u, s i = o) →
      ∑ i ∈ u, x i ≤ C * exp (-M*L o) := by
  classical
  obtain ⟨c,d,hc,hd,g⟩ := h
  obtain ⟨b,hb,bound⟩ := r (M+d+1) (by linarith)
  let J := ∑' k : ℕ, exp (-(k:ℝ))
  have j : 0 ≤ J := tsum_nonneg (fun _ => (exp_pos _).le)
  let K := c*b * exp d
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K*J,mul_nonneg hk j,?_⟩
  intro o u ho
  let shell (i : I) := ⌊A i⌋₊
  let part (k : ℕ) := u.filter (fun i => shell i = k)
  have each (k : ℕ) : ∑ i ∈ part k, x i ≤ K * exp (-M*L o) * exp (-(k:ℝ)) := by
    have cap : ((part k).card : ℝ) ≤ c * exp (d*((k:ℝ)+1)) := by
      apply g _ o _ (by positivity)
      intro i hi
      obtain ⟨hu,e⟩ := Finset.mem_filter.mp hi
      exact ⟨ho _ hu,by rw [← e]; exact (Nat.lt_floor_add_one _).le⟩
    have per (i : I) (hi : i ∈ part k) :
        x i ≤ b * exp (-M*L o - (d+1)*k) := by
      obtain ⟨hu,eq⟩ := Finset.mem_filter.mp hi
      have e := floor i
      rw [ho _ hu] at e
      have v : (k : ℝ) ≤ A i := by rw [← eq]; exact Nat.floor_le (a _)
      apply (bound i).trans
      apply mul_le_mul_of_nonneg_left _ hb
      rw [exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left e hm.le,mul_le_mul_of_nonneg_left v hd]
    calc
      _ ≤ (part k).card • (b * exp (-M*L o - (d+1)*k)) :=
        Finset.sum_le_card_nsmul _ _ _ per
      _ = ((part k).card : ℝ) * (b * exp (-M*L o - (d+1)*k)) := nsmul_eq_mul _ _
      _ ≤ (c * exp (d*((k:ℝ)+1))) * (b * exp (-M*L o - (d+1)*k)) :=
        mul_le_mul_of_nonneg_right cap (by positivity)
      _ = c*b * (exp (d*((k:ℝ)+1)) * exp (-M*L o - (d+1)*k)) := by ring
      _ = _ := by
        rw [← exp_add,show d*((k:ℝ)+1) + (-M*L o - (d+1)*k) = d + (-M*L o) + (-k) by ring,
          exp_add,exp_add]
        unfold K
        ring
  have p : ∀ i ∈ u, shell i ∈ u.image shell := fun _ hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to p]
  calc
    _ ≤ ∑ k ∈ u.image shell, K * exp (-M*L o) * exp (-(k:ℝ)) :=
      Finset.sum_le_sum (fun k _ => each k)
    _ = K * exp (-M*L o) * ∑ k ∈ u.image shell, exp (-(k:ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ K * exp (-M*L o) * J := mul_le_mul_of_nonneg_left
      (summable_exp_neg_nat.sum_le_tsum _ (fun _ _ => (exp_pos _).le)) (by positivity)
    _ = _ := by ring

theorem on_fiber (h : Growth s A) (a : ∀ i, 0 ≤ A i) (floor : ∀ i, L (s i) ≤ A i)
    (r : Rapid A x) (M : ℝ) (hm : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o : S, ∀ u : Finset {i // s i = o},
      ∑ i ∈ u, x i.val ≤ C * exp (-M*L o) := by
  obtain ⟨C,hC,h⟩ := h.estimates a floor r M hm
  refine ⟨C,hC,fun o u => ?_⟩
  let e := Function.Embedding.subtype (fun i => s i = o)
  have v : ∀ i ∈ u.map e, s i = o := by
    intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hi
    exact z.property
  simpa [Finset.sum_map,e] using h o _ v

theorem summable (h : Growth s A) (a : ∀ i, 0 ≤ A i) (r : Rapid A x) (pos : ∀ i, 0 ≤ x i)
    (o : S) : Summable (fun i : {i // s i = o} => x i.val) := by
  obtain ⟨C,_,u⟩ := h.on_fiber a (L := fun _ => 0) a r 1 zero_lt_one
  exact summable_of_sum_le (fun i => pos _) (u o)

theorem rapid (h : Growth s A) (a : ∀ i, 0 ≤ A i) (floor : ∀ i, L (s i) ≤ A i)
    (r : Rapid A x) (pos : ∀ i, 0 ≤ x i) :
    Rapid L (fun o => ∑' i : {i // s i = o}, x i.val) := by
  intro M hm
  obtain ⟨C,hC,u⟩ := h.on_fiber a floor r M hm
  exact ⟨C,hC,fun o => Real.tsum_le_of_sum_le (fun i => pos _) (u o)⟩

end Growth

end
end HaefligerThurston.Assembly.Rates
