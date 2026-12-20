import FiniteCritical.RapidCompact
import FiniteDirect.AssemblyRates

/-! Uniform smallness of both a family and its inverse. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open FiniteOrderTools.Assembly Filter Metric Real
open scoped ContDiff
variable {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w a b : I → ℝ} {x y : I → Diff E}

def Decays (w : I → ℝ) (x : I → Diff E) :=
  ∀ n, ∃ a : I → ℝ, Rates.Rapid w a ∧ ∀ i, Size (move (x i)) n (a i)

def Both (w : I → ℝ) (x : I → Diff E) := Decays w x ∧ Decays w x⁻¹

lemma zero_rate (w : I → ℝ) : Rates.Rapid w 0 :=
  fun _ _ => ⟨0,le_rfl,fun _ => by simp⟩

lemma rate_bounded (wn : ∀ i, 0 ≤ w i) (h : Rates.Rapid w a) :
    ∃ c, 0 ≤ c ∧ ∀ i, a i ≤ c := by
  obtain ⟨c,hc,b⟩ := h 1 zero_lt_one
  refine ⟨c,hc,fun i => (b i).trans ?_⟩
  exact mul_le_of_le_one_right hc (exp_le_one_iff.mpr (by linarith [wn i]))

lemma rate_add (h : Rates.Rapid w a) (k : Rates.Rapid w b) : Rates.Rapid w (a+b) := by
  intro M hm
  obtain ⟨c,hc,u⟩ := h M hm
  obtain ⟨d,hd,v⟩ := k M hm
  refine ⟨c+d,add_nonneg hc hd,fun i => ?_⟩
  rw [add_mul]
  exact add_le_add (u i) (v i)

lemma rate_scale {c : ℝ} (hc : 0 ≤ c) (h : Rates.Rapid w a) :
    Rates.Rapid w (fun i => c * a i) := by
  apply h.cost (d:=0) hc le_rfl
  simp

lemma Decays.one (w : I → ℝ) : Decays w (1 : I → Diff E) :=
  fun n => ⟨0,zero_rate w,fun _ => Size.one n⟩

lemma Decays.mul (h : Decays w x) (k : Decays w y) (wn : ∀ i, 0 ≤ w i) :
    Decays w (x*y) := by
  intro n
  obtain ⟨a,ha,hx⟩ := h n
  obtain ⟨b,hb,hy⟩ := k n
  obtain ⟨C,hC,hc⟩ := rate_bounded wn hb
  refine ⟨_,rate_add (rate_scale (show 0 ≤ (n.factorial:ℝ)*(C+1)^n by positivity) ha) hb,
    fun i => ((hx i).mul (hy i)).mono le_rfl ?_⟩
  change _ ≤ _ * a i + b i
  apply add_le_add_left
  rw [mul_right_comm (n.factorial:ℝ) _ (a i)]
  have ha' := (hx i).nonneg
  have hb' := (hy i).nonneg
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (hc i) _) _) (by positivity)

lemma Both.one (w : I → ℝ) : Both w (1 : I → Diff E) :=
  ⟨Decays.one w,by rw [inv_one];exact Decays.one w⟩

lemma Both.mul (h : Both w x) (k : Both w y) (wn : ∀ i, 0 ≤ w i) :
    Both w (x*y) :=
  ⟨h.1.mul k.1 wn, by rw [mul_inv_rev];exact k.2.mul h.2 wn⟩

lemma Both.inv (h : Both w x) : Both w x⁻¹ :=
  ⟨h.2, by rw [inv_inv];exact h.1⟩

lemma Decays.along {v : J → ℝ} (h : Decays w x) (f : J → I)
    (l : ∀ j, v j ≤ w (f j)) : Decays v (x ∘ f) := by
  intro n
  obtain ⟨a,ha,hx⟩ := h n
  exact ⟨_,(ha.copy f).relax (Eventually.of_forall l),fun j => hx _⟩

lemma Both.along {v : J → ℝ} (h : Both w x) (f : J → I)
    (l : ∀ j, v j ≤ w (f j)) : Both v (x ∘ f) :=
  ⟨h.1.along f l,h.2.along f l⟩

end FiniteOrderTools.Rapid
