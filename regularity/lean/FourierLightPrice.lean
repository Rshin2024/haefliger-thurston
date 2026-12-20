import FourierLightShift
/-!
# The monotone prefix price and its bounded forward translates at the same levels
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open Assembly.Rates
variable {τ : Trace Q J} {P : Row J→ℕ}

def ceiling (P : Row J→ℕ) (q : Row J) :=
  (Finset.range (q.2+1)).sup (fun i => P (q.1,i))

lemma below (P : Row J→ℕ) (q : Row J) : P q ≤ ceiling P q :=
  Finset.le_sup (f:=fun i => P (q.1,i)) (Finset.mem_range.mpr (Nat.lt_succ_self q.2))

lemma monotone_row (P : Row J→ℕ) (j : J) :
    Monotone (fun i => ceiling P (j,i)) := fun _ _ h =>
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

lemma ceiling_cost (L : Levels τ.family)
    (h : Cost L.weight.val (fun q => (P q:ℝ))) :
    Cost L.weight.val (fun q => (ceiling P q:ℝ)) := by
  obtain ⟨C,D,hC,hD,f⟩ := h
  refine ⟨C,D,hC,hD,fun q => ?_⟩
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup (Finset.range (q.2+1))
    ⟨q.2,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩ (fun i => P (q.1,i))
  dsimp only
  rw [ceiling,e]
  have ht := L.monotone (growth Q) q.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  exact (f _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hD)) hC)

lemma later_cost (L : Levels τ.family)
    (h : Cost L.weight.val (fun q => (P q:ℝ))) (k : ℕ) :
    Cost L.weight.val (fun q => (P (q.1,q.2+k):ℝ)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨C,D,hC,hD,f⟩ := ih
    have hk := t.κpos
    refine ⟨C,D*(4*t.κ),hC,by positivity,fun q => ?_⟩
    have h := f (succ q)
    rw [mul_assoc D]
    have e : q.2+(k+1)=(succ q).2+k := by simp only [succ];omega
    dsimp only
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (L.upper q) hD)) hC)

def price (τ : Trace Q J) (j : J) (i : ℕ) := ceiling (Gauge.cost τ) (j,i)

lemma price_mono (τ : Trace Q J) (j : J) : Monotone (price τ j) :=
  monotone_row _ _

theorem price_cost (τ : Trace Q J) (L : Levels τ.family) (k : ℕ) :
    Cost L.weight.val (fun q => (price τ q.1 (q.2+k):ℝ)) :=
  later_cost L (ceiling_cost L (τ.cost L)) k

end Light

end HaefligerThurston.Fourier.Tower
