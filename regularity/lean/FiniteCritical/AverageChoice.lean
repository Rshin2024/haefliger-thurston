import FiniteCritical.AverageStep

/-!
Choice of an actual ordered list of conjugating factors. Each state is a
list whose product is in latest-first order. The list records the original
letters too, so the final comparison uses the same order on both sides.
-/
noncomputable section
namespace Critical.Average
open FiniteOrderTools.Rapid
open MeasureTheory Set Equiv Metric Spectral
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {r m : ℕ} {a b : ℝ}

def growth (r : ℕ) : ℝ := 1 + Calculus.cost r

theorem growth_ge (r : ℕ) : 1 ≤ growth r :=
  le_add_of_nonneg_right (Calculus.cost_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem size_next {j : ℕ} {f D : Perm E}
    (hf : Small r (1/2) a f)
    (hD : Small r (1/2) (j * growth r * a) D) (hj : j * growth r * a ≤ 1) :
    Small r (1/2) ((j+1 : ℕ) * growth r * a) (f*D) := by
  refine (hf.mul hD hj).mono le_rfl ?_
  have hm : 1 + Calculus.cost r * (j * growth r * a) ≤ growth r := by
    have hle := mul_le_mul_of_nonneg_left hj (Calculus.cost_nonneg r)
    unfold growth at *
    linarith
  rw [Nat.cast_succ]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hm hf.nonneg) _).trans
    (le_of_eq (by ring))

/-- Uniform bound at every prefix plus the exact square-root selection bound. -/
theorem select_list {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u Q : ℕ → Perm E) (hQ : Q 0 = 1) (hu : ∀ j < m, u j * Q j = Q (j+1))
    (v : ℕ × ι → Perm E) (hv : ∀ t, Small r (1/2) a (v t))
    (hmean : ∀ j < m, ‖∑ i, w i • jet μ (regular (hv (j,i)))‖ ≤ b)
    (hsize : (m:ℝ)*growth r*a ≤ 1)
    (hdet : Calculus.detCost E * ((m:ℝ)*growth r*a) ≤ 1/2) :
    ∃ xs : List (ℕ × ι), xs.length = m ∧ (xs.map fun t => u t.1).prod = Q m ∧
      ∃ hD : Small r (1/2) ((m:ℝ)*growth r*a) (xs.map v).prod,
        ‖jet μ (regular hD)‖ ≤
          Real.sqrt m * (pullCost E r * (count E r * (volFactor μ * a))) +
          m * (pullCost E r * b) := by
  let step := fun (j : ℕ) (xs : List (ℕ × ι)) (i : ι) => (j,i) :: xs
  let vec := fun xs => jet μ (regular_list hv xs)
  let valid := fun (j : ℕ) (xs : List (ℕ × ι)) =>
    xs.length = j ∧ (xs.map fun t => u t.1).prod = Q j ∧
      Small r (1/2) ((j:ℝ)*growth r*a) (xs.map v).prod
  have hz : vec [] = 0 := by
    refine (jet_congr μ (regular_list hv []) (Regular.zero E r) ?_).trans (jet_zero μ _)
    funext x
    change x - x = (0:E)
    exact sub_self x
  have hstart : valid 0 [] := by
    refine ⟨rfl, hQ.symm, ?_⟩
    simpa using (Small.one (E := E) r (1/2))
  have hg := zero_le_one.trans (growth_ge r)
  have hj (j : ℕ) (h : j < m) :
      (j:ℝ)*growth r*a ≤ (m:ℝ)*growth r*a :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le : (j:ℝ) ≤ m) hg) ha
  have hd (j : ℕ) (h : j < m) :
      Calculus.detCost E * ((j:ℝ)*growth r*a) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hj j h)
      (zero_le_one.trans (Calculus.detCost_ge E))).trans hdet
  have hstable : ∀ j, j < m → ∀ xs, valid j xs → ∀ i, valid (j+1) (step j xs i) := by
    intro j h xs hx i
    refine ⟨congrArg Nat.succ hx.1, ?_, size_next (hv (j,i)) hx.2.2 ((hj j h).trans hsize)⟩
    change u j * (xs.map fun t => u t.1).prod = Q (j+1)
    rw [hx.2.1, hu j h]
  have hp := pullCost_nonneg E r
  have hc := count_nonneg E r
  have he := volFactor_nonneg μ
  have choice := greedy w hw hw1 step [] vec hz valid hstart
    (by positivity : 0 ≤ pullCost E r * (count E r * (volFactor μ * a)))
    (mul_nonneg hp hb) hstable
    (fun j h xs hx i => jump_bound μ hr hx.2.2 ((hj j h).trans hsize) (hd j h)
      (hv (j,i)) (regular_list hv (step j xs i)))
    (fun j h xs hx => jump_mean μ w (fun i => v (j,i)) hr hx.2.2
      ((hj j h).trans hsize) (hd j h)
      (fun i => regular (hv (j,i))) (fun i => regular_list hv (step j xs i)) (hmean j h))
  obtain ⟨p, hgood, hnorm⟩ := choice
  exact ⟨play step [] p, hgood.1, hgood.2.1, hgood.2.2, hnorm⟩

end Critical.Average
