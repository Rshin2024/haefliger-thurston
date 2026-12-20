import FiniteCritical.LaunchCore
import FiniteCritical.AverageActor

/-! The Hilbert-jet estimate also controls the sum of all squared
operator-norm integrals, in addition to the requested top derivative. -/
noncomputable section
namespace Critical.Launch
open Equiv MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {r : ℕ} {a b ε δ : ℝ} {D : Perm E}

def sqNorm (μ : Measure E) (r : ℕ) (D : Perm E) : ℝ :=
  ∑ j ∈ Finset.range (r+1), ∫ x, ‖iteratedFDeriv ℝ j ((D:E → E) - id) x‖^2 ∂μ

lemma sqNorm_dominates (μ : Measure E) {j : ℕ} (hj : j ≤ r) (D : Perm E) :
    (∫ x, ‖iteratedFDeriv ℝ j ((D:E → E) - id) x‖^2 ∂μ) ≤ sqNorm μ r D := by
  unfold sqNorm
  exact Finset.single_le_sum (f:=fun i =>
    ∫ x, ‖iteratedFDeriv ℝ i ((D:E → E) - id) x‖^2 ∂μ)
    (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

def Full (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (r : ℕ) : Prop :=
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (C e : ℝ) (F : List (Perm E)) (m : ℕ), 1 ≤ C ∧ 0 < e ∧
      (∀ x ∈ F, Actor 4 x) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ e → ∀ Y : Perm E, Small r 1 ε Y →
        ∃ D : Perm E, Small r (1/2) (C₁*ε) D ∧ sqNorm μ r D ≤ (δ*ε)^2 ∧
          Word.Rep (Small r 4 (C*ε)) F m (Y * D⁻¹)

theorem Full.ready {μ : Measure E} (h : Full E μ r) : Ready E μ r := by
  obtain ⟨C₁,h₁,w⟩ := h
  refine ⟨C₁,h₁,?_⟩
  intro δ hd
  obtain ⟨C,e,F,m,hC,he,hf,t⟩ := w δ hd
  refine ⟨4,C,e,F,m,by norm_num,hC,he,hf,?_⟩
  intro ε hε h Y hy
  obtain ⟨D,hD,s,u⟩ := t ε hε.le h Y hy
  exact ⟨D,hD,(sqNorm_dominates μ le_rfl D).trans
    (s.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))),u⟩

variable [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

lemma sqNorm_jet (h : Small r a b D) :
    sqNorm μ r D ≤ (r+1 : ℕ) * (4 * ‖Average.jet μ (Average.regular h)‖^2) := by
  have e := Finset.sum_le_sum (s:=Finset.range (r+1))
    (f:=fun i => ∫ x, ‖iteratedFDeriv ℝ i ((D:E → E) - id) x‖^2 ∂μ)
    (g:=fun _ => 4 * ‖Average.jet μ (Average.regular h)‖^2)
    (fun i hi => Average.jet_dominates μ (Average.regular h)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
  exact e

def gain (r : ℕ) (δ : ℝ) := δ / (2 * (r+1 : ℕ))

lemma gain_pos (r : ℕ) (hδ : 0 < δ) : 0 < gain r δ := by
  unfold gain
  positivity

lemma gained (h : Small r a b D)
    (hjet : ‖Average.jet μ (Average.regular h)‖ ≤ gain r δ * ε) :
    sqNorm μ r D ≤ (δ*ε)^2 := by
  have n := pow_le_pow_left₀ (norm_nonneg _) hjet 2
  apply (sqNorm_jet h).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : (0:ℝ) ≤ (r+1 : ℕ))).trans ?_
  have hp : (1:ℝ) ≤ (r+1 : ℕ) := by exact_mod_cast (Nat.succ_pos r)
  calc
    _ = (δ*ε)^2 / (r+1:ℕ) := by unfold gain; field_simp; ring
    _ ≤ _ := div_le_self (sq_nonneg _) hp

/-- Form of the averaged output before the directional tests are converted back
to the actual operator norms. -/
def JetStep (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (r : ℕ) (C₀ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (η c C : ℝ) (F : List (Perm E)) (m : ℕ),
      0 < η ∧ 0 < c ∧ 1 ≤ C ∧ (∀ x ∈ F, Actor 4 x) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ H : Perm E,
        Small r (3/8) (C₀*ε) H → Small (r-1) (3/8) (η*ε) H →
        ∃ D : Perm E, Word.Rep (Small r 4 (C*ε)) F m (H*D⁻¹) ∧
          ∃ hd : Small r (1/2) (C₁*ε) D, ‖Average.jet μ (Average.regular hd)‖ ≤ δ*ε

theorem join_jet {C₀ : ℝ} (p : Prepared E r C₀) (d : JetStep E μ r C₀) :
    Full E μ r := by
  obtain ⟨C₁,h₁,q⟩ := d
  refine ⟨C₁,h₁,?_⟩
  intro δ hδ
  obtain ⟨η,c,C,G,n,hη,hc,_,hg,avg⟩ := q (gain r δ) (gain_pos r hδ)
  obtain ⟨B,b,F,m,hB,hb,hf,h⟩ := p η hη
  refine ⟨max B C,min b c,F ++ G,m+n,hB.trans (le_max_left _ _),
    lt_min hb hc,append_actors hf hg (by norm_num),?_⟩
  intro ε he e Y hy
  obtain ⟨H,hH,hL,ph⟩ := h ε he (le_min_iff.mp e).1 Y hy
  obtain ⟨D,pd,hd,s⟩ := avg ε he (le_min_iff.mp e).2 H hH hL
  exact ⟨D,hd,gained hd s,chain ph pd (by norm_num) he⟩

theorem of_jet (I : Type) [Fintype I] [Nonempty I]
    {μ : Measure (EuclideanSpace ℝ I)} [μ.IsAddHaarMeasure] (hr : 1 ≤ r)
    (h : ∀ C₀ : ℝ, 1 ≤ C₀ → JetStep (EuclideanSpace ℝ I) μ r C₀) :
    Full (EuclideanSpace ℝ I) μ r := by
  obtain ⟨C₀,hC,p⟩ := prepare I hr
  exact join_jet p (h C₀ hC)

end Critical.Launch
