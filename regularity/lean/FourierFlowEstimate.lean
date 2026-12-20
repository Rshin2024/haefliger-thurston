import FourierTameWord
/-!
# Sharp derivative growth of generated letters at every active clock

The single numerical threshold already required for the graph prisms
implies the spatial smallness test for every derivative order.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Topology ContDiff NNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k r : ℕ}

lemma clock_identity (ι : Type) [Fintype ι] (N : ℕ) (H t R : ℝ) :
    Torus.clock ι N*t*R*H^(Fintype.card ι+1) =
      (1+Fintype.card ι) * (number ι (nominal H N)*Torus.slope ι (nominal H N)) *
        (t*(N*R)) := by
  unfold Torus.clock mass rate nominal number Torus.slope
  rw [←mul_assoc (3:ℝ) ((N-1:ℕ):ℝ),mul_pow,pow_succ H]
  ring

lemma loss_dim (ι : Type) [Fintype ι] {L : ℝ} (hl : 1≤L) :
    1+Fintype.card ι ≤ loss ι L := by
  have h : 1 ≤ 3*L := by linarith
  have hn : (Fintype.card ι:ℝ) ≤ number ι L := le_mul_of_one_le_right
    (Nat.cast_nonneg _) (one_le_pow₀ h)
  have hs : 0 ≤ Torus.slope ι L := by unfold Torus.slope;positivity
  exact add_le_add_right (hn.trans (le_mul_of_one_le_right
    ((Nat.cast_nonneg _).trans hn) (le_add_of_nonneg_right hs))) _

lemma cost_nn (ι : Type) [Fintype ι] (N r : ℕ) : 0 ≤ derivativeCost ι N r := by
  have h := Evaluation.Map.cost_one ι (Evaluation.height_nn ι zero_le_one r) r
  unfold derivativeCost highCost Evaluation.normCost mass number rate Torus.slope
  positivity

namespace Schedule
variable (s : Schedule ι H n) {x : F ι H n}

lemma spatial_clock (e : s.Live k) :
    Torus.clock ι (n+2)*s.t*s.bound k*H.val^(Fintype.card ι+1) ≤ 1/2 := by
  let N := n+2
  let L := nominal H.val N
  have hl : 1 ≤ L := nom_one H.property (by unfold N;omega)
  have hk := (basic ι (zero_le_one.trans hl)).1
  have hn : 0 ≤ number ι L := by unfold number;positivity
  have hs : 0 ≤ Torus.slope ι L := by unfold Torus.slope;positivity
  have hp := mul_le_mul (loss_dim ι hl) (basic ι (zero_le_one.trans hl)).2.2
    (mul_nonneg hn hs) (zero_le_one.trans hk)
  have ht := s.pos
  have hr := s.nn k
  have h₀ := s.gentle e
  rw [clock_identity]
  apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ s.t*(N*s.bound k))).trans
  change loss ι L * (s.t * (loss ι L * N * s.bound k)) ≤ 1/2 at h₀
  exact le_trans (le_of_eq (show loss ι L * loss ι L * (s.t * (N*s.bound k)) =
    loss ι L * (s.t * (loss ι L * N * s.bound k)) by ring)) h₀

def flowBound (k r : ℕ) :=
  derivativeCost ι (n+2) r * s.t * s.bound k * H.val^(Fintype.card ι+r)

lemma flowBound_nn (k r : ℕ) : 0 ≤ s.flowBound k r := by
  have h := cost_nn ι (n+2) r
  have t := s.pos
  have a := s.nn k
  have b := H.property
  unfold flowBound;positivity

lemma generated_high [Nonempty ι] (e : s.Live k)
    (u : Stage.Bound (n+2) s.t (s.rad k) (s.bound k) x) (r : ℕ) :
    torusGauge (flow s.t x) r ≤ s.flowBound k r := by
  have h := Torus.displacement (effective u) s.pos s.unit (s.nn k) H.property
    (by omega) (s.spatial_clock e) (z:=1) (by norm_num) r
  exact torusGauge_le h

lemma generated_low (e : s.Live k)
    (u : Stage.Bound (n+2) s.t (s.rad k) (s.bound k) x) :
    torusGauge (flow s.t x) 1 ≤ 3 := by
  have h := effective u
  have a : s.Link k x (flow s.t x) := represented_self s.pos.le (s.nn k) h
  have h₀ := s.link_small e a
  have hl := h.gentle_lip s.pos s.unit (s.nn k) H.property (by omega) (s.gentle e)
  have he := (Stage.regular s.t x).omega_lip hl
  have hc : LipschitzWith (3:ℝ≥0) (AffinePlot.Sheets.displacement (flow s.t x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm,dist_eq_norm,AffinePlot.Sheets.displacement,action_flow,
      Pi.sub_apply,Pi.sub_apply,id_eq,id_eq,sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    push_cast
    linarith [he v w]
  apply torusGauge_le
  intro v i hi
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]
    exact (h₀ v).trans (by norm_num)
  · rw [norm_iteratedFDeriv_one]
    exact (norm_fderiv_le_of_lipschitz ℝ hc).trans (by norm_num)

end Schedule
end HaefligerThurston.Fourier
