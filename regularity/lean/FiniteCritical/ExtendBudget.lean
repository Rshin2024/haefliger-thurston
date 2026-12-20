import FiniteCritical.ExtendGrid
import FiniteCritical.ExtendDefs

/-! Fixed constants and the small fields after concentration. -/
noncomputable section
namespace Critical.Extend

open Metric Set MeasureTheory Equiv
open Critical.Overlap Critical.GridBuild Critical.Reproduce
open FiniteOrderTools

variable {r M : ℕ} {K C ε : ℝ}

def target (r : ℕ) := 1 / (8 * (1 + Calculus.cost r))

theorem target_pos (r : ℕ) : 0 < target r := by
  have hc := Calculus.cost_nonneg r
  unfold target
  positivity

theorem target_mul (r : ℕ) (ε : ℝ) :
    target r * ε * (1 + Calculus.cost r) = ε/8 := by
  have hc : 0 < 1+Calculus.cost r := by linarith [Calculus.cost_ge r]
  unfold target
  field_simp

def bound (r : ℕ) (C : ℝ) := C + target r

theorem bound_ge (r : ℕ) (hC : 1 ≤ C) : 1 ≤ bound r C :=
  hC.trans (le_add_of_nonneg_right (target_pos r).le)

def cutoff (r : ℕ) (C : ℝ) := 1 / (2 * Calculus.cost r * bound r C)

theorem cutoff_pos (r : ℕ) (hC : 1 ≤ C) : 0 < cutoff r C := by
  have hc := zero_lt_one.trans_le (Calculus.cost_ge r)
  have hb := zero_lt_one.trans_le (bound_ge r hC)
  unfold cutoff
  positivity

theorem small_enough (r : ℕ) (hC : 1 ≤ C) (he : ε ≤ cutoff r C) :
    2 * Calculus.cost r * (C*ε + target r * ε) ≤ 1 := by
  have hc := zero_lt_one.trans_le (Calculus.cost_ge r)
  have hb := zero_lt_one.trans_le (bound_ge r hC)
  rw [←add_mul,←mul_assoc]
  exact (le_div_iff₀' (by positivity : 0 < 2 * Calculus.cost r * bound r C)).mp he

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {I : Type*}
    {E : Set X} {P : Grid I E r M K} {D : Perm X} {f : X → X}

/-- Threshold for the maximal function, as a multiple of ε. -/
def levelCoeff (W : Kernel μ r) (M : ℕ) (K : ℝ) :=
  target r / amplification W M K

omit [BorelSpace X] in
theorem level_pos (W : Kernel μ r) (M : ℕ) (hK : 1 ≤ K) :
    0 < levelCoeff W M K :=
  div_pos (target_pos r) (zero_lt_one.trans_le (amplification_ge W M (zero_le_one.trans hK)))

omit [BorelSpace X] in
theorem level_le (W : Kernel μ r) (M : ℕ) (hK : 1 ≤ K) :
    levelCoeff W M K ≤ target r :=
  div_le_self (target_pos r).le (amplification_ge W M (zero_le_one.trans hK))

omit [BorelSpace X] in
theorem amplification_cancel (W : Kernel μ r) (M : ℕ) (hK : 1 ≤ K) (ε : ℝ) :
    amplification W M K * (levelCoeff W M K * ε) = target r * ε := by
  have h := zero_lt_one.trans_le (amplification_ge W M (zero_le_one.trans hK))
  rw [levelCoeff,←mul_assoc,mul_div_cancel₀ _ h.ne']

variable [Nontrivial X] [ProperSpace X]

omit [BorelSpace X] in
theorem concentrated (W : Kernel μ r) (hg : Regular P) (hr : 1 ≤ r) (hC : 1 ≤ C)
    (he : 0 < ε) (hs : ε ≤ cutoff r C)
    (hD : Small r (1/2) (C*ε) D) (hd : (D : X → X) - id = f)
    (hB : E ⊆ closedBall (0:X) (5/8))
    (hin : ∀ x ∈ E, ‖iteratedFDeriv ℝ r (blend P (fields P W f)) x‖ ≤
      amplification W M K * (levelCoeff W M K * ε))
    (hoff : ∀ x, x ∉ E → ‖iteratedFDeriv ℝ r f x‖ ≤ levelCoeff W M K * ε)
    (hl : Little E (f-blend P (fields P W f)) r) :
    ∃ G H : Perm X, D = G*H ∧ Small r 1 (ε/8) G ∧ Small r 1 (bound r C * ε) H ∧
      Flat E ((H : X → X)-id) r (bound r C * ε) := by
  have hf : ContDiff ℝ r f := hd ▸ hD.regular.sub contDiff_id
  have htop (x : X) (hx : x ∈ E) :
      ‖iteratedFDeriv ℝ r (blend P (fields P W f)) x‖ ≤ target r * ε :=
    (hin x hx).trans_eq (amplification_cancel W M P.constant ε)
  have hout (x : X) (hx : x ∉ E) :
      ‖iteratedFDeriv ℝ r f x‖ ≤ target r * ε :=
    (hoff x hx).trans (mul_le_mul_of_nonneg_right (level_le W M P.constant) he.le)
  obtain ⟨G,H,hGH,hH,_,hG',hH',hflat,_⟩ := factor_interior hr
    (hD.mono (by norm_num : (1/2:ℝ) ≤ 5/8) le_rfl) hd hg.open_set hB (by norm_num)
    (hg.blend_smooth (fields_regular P W hf)) hl htop hout (small_enough r hC hs)
  rw [target_mul] at hG'
  rw [← add_mul] at hH' hflat
  exact ⟨G,H,hGH,hG'.mono (by norm_num) le_rfl,hH'.mono (by norm_num) le_rfl,hH.symm ▸ hflat⟩

end Critical.Extend
