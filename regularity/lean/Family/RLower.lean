import Family.RLowerInt
import Family.CGroup
import Family.CChain

/-! The weak tests remove all uniformly Lipschitz lower-order chain-rule terms. -/
noncomputable section
namespace HTFamily
open Filter MeasureTheory Metric
open scoped Topology

variable {d : ℕ}

private theorem rLowerInt {U : Probe d} {w : Weight d}
    (hu : good U) (hw : lip w) (n : ℕ) (l : Ind d) :
    Integrable (fun x => w n x * U n x l) := by
  obtain ⟨hc, R, _, _, hs⟩ := hu
  have hc' : Continuous (fun x => U n x l) := (continuous_apply l).comp (hc n)
  apply ((hw.continuous n).mul hc').integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E d) R)
  intro x hx
  have out : R < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  simp [hs n x out]

variable [NeZero d]

private theorem rLowerFormCont {g : Maps d} (hg : uniformD g) (n : ℕ) :
    Continuous (form (g n)) := by
  obtain ⟨_, _, fg⟩ := hg
  exact continuous_pi fun l => (continuous_eval_const (fun j => basis (l j))).comp
    (fg n).log_regular.continuous_iteratedFDeriv'

theorem r_lower_of_lip (U : Probe d) (g h : Maps d) (w : Weight d)
    (hg : uniformD g) (hh : uniformD h) (hw : lip w) (hu : good U)
    (hwk : ∀ v : Weight d, lip v → ∀ l : Ind d,
      Tendsto (fun n => ∫ x, v n x * U n x l) atTop (𝓝 0))
    (hl : ∀ l : Ind d, lip (fun n x =>
      form ((g*h) n) x l - form (h n) x l - rLead (g n) (h n) x l)) :
    Tendsto (fun n => observe (g*h) U w n - observe h U w n -
      test (fun n => rLead (g n) (h n)) U w n) atTop (𝓝 0) := by
  let b : Ind d → Weight d := fun l n x => w n x *
    (form ((g*h) n) x l - form (h n) x l - rLead (g n) (h n) x l)
  have hb (l : Ind d) : lip (b l) := hw.mul (hl l)
  have hlim : Tendsto (fun n => ∑ l, ∫ x, b l n x * U n x l) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (f := fun l n => ∫ x, b l n x * U n x l)
        (fun l _ => hwk (b l) (hb l) l))
  apply hlim.congr
  intro n
  have hx := r_test_integrable hw hu n (rLowerFormCont (hg.mul hh) n)
  have hy := r_test_integrable hw hu n (rLowerFormCont hh n)
  have hz := r_lead_integrable hg hh hw hu n
  have hd : Integrable (fun x => w n x * dot (form ((g*h) n) x) (U n x) -
      w n x * dot (form (h n) x) (U n x)) := hx.sub hy
  unfold observe test
  rw [← integral_finsetSum Finset.univ (f := fun l x => b l n x * U n x l)
    (fun l _ => rLowerInt hu (hb l) n l), ← integral_sub hx hy, ← integral_sub hd hz]
  simp only [b, dot, Finset.mul_sum, mul_sub, sub_mul, ← Finset.sum_sub_distrib,
    ← mul_assoc]

theorem r_lower (U : Probe d) (g h : Maps d) (w : Weight d)
    (hg : uniformD g) (hh : uniformD h) (hw : lip w) (hu : good U)
    (hwk : ∀ v : Weight d, lip v → ∀ l : Ind d,
      Tendsto (fun n => ∫ x, v n x * U n x l) atTop (𝓝 0)) :
    Tendsto (fun n => observe (g*h) U w n - observe h U w n -
      test (fun n => rLead (g n) (h n)) U w n) atTop (𝓝 0) :=
  r_lower_of_lip U g h w hg hh hw hu hwk (uniformD.form_chain hg hh)

end HTFamily
