import PathsWeight

/-! Polynomial and bounded-window operations at the slower weight.
In particular all resulting widths are subexponential in the
original compression levels. -/

noncomputable section
namespace HaefligerThurston.Paths
open Assembly.Rates Fourier Fourier.Tower Filter Real
open scoped Classical

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Round.Plan ι p} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {f g : J → ℕ → ℕ}

def Subcost (L : Tower.Levels τ.family) (f : J → ℕ → ℕ) :=
  Cost (Weight.val L) (fun q => (f q.1 q.2 : ℝ))

namespace Subcost

lemma const (L : Tower.Levels τ.family) (k : ℕ) : Subcost L (fun _ _ => k) :=
  Cost.constant _ _ (Nat.cast_nonneg k)

lemma add (a : Subcost L f) (e : Subcost L g) : Subcost L (fun i j => f i j + g i j) := by
  unfold Subcost at *
  simp only [Nat.cast_add]
  exact a.add e (fun i => zero_le_one.trans (Weight.one L (growth Q) i))

lemma mul (a : Subcost L f) (e : Subcost L g) : Subcost L (fun i j => f i j * g i j) := by
  unfold Subcost at *
  simp only [Nat.cast_mul]
  exact a.mul e (fun _ => Nat.cast_nonneg _)

lemma pow (a : Subcost L f) (k : ℕ) : Subcost L (fun i j => (f i j)^k) := by
  induction k with
  | zero => simp only [pow_zero];exact const _ _
  | succ k ih => simp only [pow_succ];exact ih.mul a

lemma smaller (a : Subcost L f) (u : ∀ i j, g i j ≤ f i j) : Subcost L g :=
  Cost.smaller a (fun _ => Nat.cast_le.mpr (u _ _))

lemma later (a : Subcost L f) (k : ℕ) : Subcost L (fun i j => f i (j+k)) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    obtain ⟨C,D,hC,hD,e⟩ := ih
    have w := Weight.factor_pos (growth Q)
    refine ⟨C,D*Weight.factor p,hC,by positivity,fun q => ?_⟩
    have b := e (Tower.succ q)
    have u : q.2+(k+1)=(Tower.succ q).2+k := by simp only [Tower.succ];omega
    dsimp only
    rw [u,mul_assoc D]
    exact b.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Weight.adjacent L (growth Q) q) hD)) hC)

lemma ceiling (a : Subcost L f) : Subcost L (fun i j => Light.ceiling (fun q => f q.1 q.2) (i,j)) := by
  obtain ⟨C,D,hC,hD,e⟩ := a
  refine ⟨C,D,hC,hD,fun q => ?_⟩
  obtain ⟨i,hi,g⟩ := Finset.exists_mem_eq_sup (Finset.range (q.2+1))
    ⟨q.2,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩ (f q.1)
  change (↑((Finset.range (q.2+1)).sup (f q.1)) : ℝ) ≤ _
  rw [g]
  exact (e (q.1,i)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Weight.monotone L (growth Q) q.1
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hD)) hC)

lemma polynomial (a : Subcost L f) {P : (ℕ → ℕ) → ℕ → ℕ} (e : Pos.Poly P) :
    Subcost L (fun i => P (f i)) := by
  obtain ⟨c,d,u⟩ := e
  apply (((a.ceiling.later c).add (const L 2)).pow d).smaller
  intro i j
  apply u
  intro l m
  exact Finset.le_sup (f:=f i) (Finset.mem_range.mpr (Nat.lt_succ_of_le m.2))

lemma levels (L : Tower.Levels τ.family) : Subcost L (fun i j => L.ρ (i,j)) := by
  refine ⟨1,2,zero_le_one,by norm_num,fun q => ?_⟩
  rw [one_mul,two_mul,Real.exp_add]
  have h := Weight.one L (growth Q) q
  have t := le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (Weight.val L q))
  exact (Weight.square L (growth Q) q).trans
    (by rw [sq];exact mul_self_le_mul_self (zero_le_one.trans h) t)

lemma stages (L : Tower.Levels τ.family) : Subcost L (fun _ n => n+1) := by
  apply (levels L).smaller
  intro i n
  induction n with
  | zero => exact L.pos _
  | succ n ih =>
    have a : (L.ρ (i,n):ℝ) < L.ρ (i,n+1) :=
      lt_of_lt_of_le (lt_mul_of_one_lt_left (L.positive _) (by linarith [growth Q] : 1<p.κ/4))
        (L.lower (i,n))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Nat.cast_lt.mp a))

lemma expense_bound (L : Tower.Levels τ.family) (q : Row J) :
    expense τ.family q ≤ Weight.val L q :=
  (le_add_of_nonneg_right zero_le_one).trans
    ((mid_ge (Weight.base τ.family) L.weight.val q).trans (Weight.major L (growth Q) q))

theorem gauge (L : Tower.Levels τ.family) : Subcost L (fun i j => Gauge.cost τ (i,j)) := by
  have e : Subcost L (fun i j => Diagram.bound τ (i,j)+2) := by
    have h := Q.globalPos
    have c := Weight.factor_pos (growth Q)
    refine ⟨1,Q.W₀*(1+Weight.factor p),zero_le_one,by positivity,fun q => ?_⟩
    simp only [one_mul,Nat.cast_add,Nat.cast_ofNat]
    rw [← log_le_iff_le_exp (by positivity),mul_assoc Q.W₀,add_mul,one_mul]
    exact (τ.combined q).trans (mul_le_mul_of_nonneg_left
      (add_le_add (expense_bound L q)
        ((expense_bound L (Tower.succ q)).trans (Weight.adjacent L (growth Q) q))) h.le)
  exact e.pow _

end Subcost
end HaefligerThurston.Paths
