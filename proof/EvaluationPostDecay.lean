import EvaluationPostFilter
/-!
# Low-order calculus after the output perturbation

For each fixed order only finitely many input orders are used. No
high-order derivative claim is derived by repeated low-order estimates.
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid Smooth Filter Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Family (ι : Type) [Fintype ι] := Batch ι → Diff (Space ι)

def Decay (n : ℕ) (G : Family ι) := ∀ r, Rate n (fun p => gauge (G p) r)

namespace Decay
variable {n m : ℕ} {G F : Family ι}

lemma low (h : Decay (n+1) G) (r : ℕ) : ∀ᶠ p in near ι, gauge (G p) r ≤ 1 :=
  (h r).small (by omega) zero_lt_one

lemma weaken (h : Decay n G) (e : m ≤ n) : Decay m G := fun r => (h r).weaken e

lemma one (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) : Decay n (1 : Family ι) := by
  intro r
  exact ⟨_, Evaluation.Cheap.const (show (0:ℝ) ≤ 0 from le_rfl),
    Eventually.of_forall fun p => by change gauge (1:Diff (Space ι)) r ≤ _;rw [gauge_one,zero_mul]⟩

lemma mul (h : Decay (n+1) G) (k : Decay (n+1) F) : Decay (n+1) (G*F) := by
  intro r
  have hC : 0 ≤ (r.factorial : ℝ)*2^r := by positivity
  apply (((h r).scale hC).add (k r)).mono
  filter_upwards [k.low r] with p hp
  rw [Pi.mul_apply]
  apply (gauge_le ((gauge_size (G p) r).mul (gauge_size (F p) r))).trans
  apply add_le_add_left
  rw [mul_right_comm (r.factorial:ℝ)]
  have hu := gauge_nn (F p) r
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity))
    (gauge_nn _ _)

lemma inv (h : Decay (n+1) G) : Decay (n+1) G⁻¹ := by
  intro r
  induction r with
  | zero => exact (h 0).mono (Eventually.of_forall fun p => inverse_zero _ _)
  | succ r ih =>
    have hc : 0 ≤ coefficient r := by unfold coefficient;positivity
    have e := ((h (r+1)).scale hc).small (by omega) (show (0:ℝ)<1/2 by norm_num)
    apply ((h (r+1)).scale (by positivity : 0 ≤ 2*(1+coefficient r))).mono
    filter_upwards [e,ih.small (by omega) zero_lt_one] with p hp hl
    have q := inverse_estimate (G p) r hl
    change coefficient r * gauge (G p) (r+1) ≤ 1/2 at hp
    change gauge (G p)⁻¹ (r+1) ≤ 2*(1+coefficient r)*gauge (G p) (r+1)
    linarith [mul_le_mul_of_nonneg_right hp (gauge_nn (G p)⁻¹ (r+1))]

lemma conj (h : Decay (n+1) G) (k : Decay 1 F) : Decay (n+1) (F*G*F⁻¹) := by
  intro r
  let C := (r.factorial:ℝ)*(cost r*2*2^r)*3^r
  have hc : 0 ≤ C := by have := cost_nonneg r;unfold C;positivity
  apply ((h r).scale hc).mono
  filter_upwards [k.low (r+1),k.inv.low (r+1),h.low r] with p ha hb hg
  have u := gauge_size (G p) r
  have v := (gauge_size (F p) (r+1)).action
  have w := (gauge_size ((F p)⁻¹) (r+1)).action
  change gauge (F p)⁻¹ (r+1) ≤ 1 at hb
  have e := u.conjugate (F p) isClosed_univ convex_univ
    (fun _ hx => (hx (Set.mem_univ _)).elim) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 2)
    (fun x _ => (v x).mono le_rfl (by linarith))
    (fun x _ => (w _).mono le_rfl (by linarith))
  apply (gauge_le e).trans
  have hh := gauge_nn (G p) r
  have hc' := cost_nonneg r
  have hu := pow_le_pow_left₀ (show 0 ≤ gauge (G p) r + 1 by positivity)
    (show gauge (G p) r + 1 ≤ 2 by linarith) r
  unfold loss C
  norm_num
  calc
    _ ≤ (r.factorial:ℝ)*(cost r*2*2^r*gauge (G p) r)*3^r := by gcongr
    _ = _ := by ring

end Decay
end HaefligerThurston.Post
