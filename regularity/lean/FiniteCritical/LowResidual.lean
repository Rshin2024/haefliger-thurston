import FiniteCritical.LowApprox

/-!
The residual H = W⁻¹Y.  The constant for its top derivatives is independent
of the requested lower-order accuracy and of both smoothing parameters.
-/
noncomputable section
namespace Critical.Low
open FiniteOrderTools.Rapid Metric MeasureTheory Equiv
open scoped ContDiff Topology

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {B η ε : ℝ} {Y W H : Perm E}

def top (r : ℕ) (B : ℝ) : ℝ :=
  B + 2 * Calculus.cost r * (B+1) * (1+Calculus.cost r)

def loss (n : ℕ) (B : ℝ) : ℝ :=
  (Calculus.cost n + 1) * (B+1) * top (n+1) B

theorem top_ge (r : ℕ) (hB : 0 ≤ B) : 1 ≤ top r B := by
  have h := Calculus.cost_ge r
  have h0 := Calculus.cost_nonneg r
  have a : 1 ≤ 2 * Calculus.cost r * (B+1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  exact le_add_of_nonneg_of_le hB (one_le_mul_of_one_le_of_one_le a (by linarith))

structure Threshold (n : ℕ) (B η ε : ℝ) : Prop where
  pos : 0 ≤ ε
  input : B*ε ≤ 1
  inverse : 2*Calculus.cost (n+1)*((B+1)*ε) ≤ 1
  output : top (n+1) B*ε ≤ 1
  lower : loss n B*ε ≤ η/2

theorem threshold (n : ℕ) (B : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε, 0 ≤ ε → ε ≤ c → Threshold n B η ε := by
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ Threshold n B η t := by
    filter_upwards [self_mem_nhdsWithin,spend B zero_lt_one,
      spend (2*Calculus.cost (n+1)*(B+1)) zero_lt_one,spend (top (n+1) B) zero_lt_one,
      spend (loss n B) (by positivity : 0 < η/2)] with t ht h1 h2 h3 h4
    exact ⟨ht,le_of_lt ht,h1,by rwa [← mul_assoc],h3,h4⟩
  obtain ⟨c,hc,hs⟩ := ev.exists
  refine ⟨c,hc,?_⟩
  intro u h0 hu
  have e (a t : ℝ) (ht : 0 ≤ t) (h : a*c ≤ t) : a*u ≤ t := by
    rcases le_total a 0 with h'|h'
    · exact (mul_nonpos_of_nonpos_of_nonneg h' h0).trans ht
    exact (mul_le_mul_of_nonneg_left hu h').trans h
  exact ⟨h0,e _ _ zero_le_one hs.input,by
    rw [← mul_assoc]
    exact e _ _ zero_le_one (by rw [mul_assoc];exact hs.inverse),
    e _ _ zero_le_one hs.output,e _ _ (by positivity) hs.lower⟩

omit [NormedSpace ℝ E] in
theorem residual_eq (eq : Y = W*H) :
    (H:E → E) - id =
      (((Y:E → E) - id) - ((W:E → E) - id)) -
        (((W:E → E) - id) ∘ (H:E → E) - ((W:E → E) - id)) := by
  rw [eq]
  funext x
  simp only [Pi.sub_apply,id_eq,Function.comp_apply,Perm.mul_apply]
  abel

lemma residual_top (th : Threshold r B η ε)
    (hy : Small (r+1) (1/4) (B*ε) Y)
    (hw : Small (r+1) (3/8) ((B+1)*ε) W) :
    Small (r+1) (3/8) (top (r+1) B * ε) (W⁻¹ * Y) := by
  have a := (hw.inv th.inverse)
  have h := a.mul (hy.mono (by norm_num : (1:ℝ)/4 ≤ 3/8) le_rfl) th.input
  have hn := Calculus.cost_nonneg (r+1)
  apply h.mono le_rfl
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_of_le_one_right hn th.input)) a.nonneg)).trans_eq ?_
  unfold top
  ring

lemma residual_lower (th : Threshold r B η ε)
    (hy : Small (r+1) (1/4) (B*ε) Y)
    (hw : Small (r+1) (3/8) ((B+1)*ε) W)
    (err : Size (((Y:E → E)-id) - ((W:E → E)-id)) r (η/2*ε)) :
    Small r (3/8) (η*ε) (W⁻¹ * Y) := by
  let H := W⁻¹ * Y
  have hs : Small (r+1) (3/8) (top (r+1) B * ε) H := residual_top th hy hw
  have hf := Calculus.lower hs.regular (Nat.le_succ r)
  have eq : Y = W*H := by simp [H]
  refine ⟨hs.supp,hf,Calculus.lower hs.back (Nat.le_succ r),?_⟩
  have sw : ContDiff ℝ (r+1:ℕ) ((W:E → E)-id) := hw.regular.sub contDiff_id
  have s₀ := Calculus.lower sw (Nat.le_succ r)
  have d := Calculus.drift sw hf (lower hw.size) (grow hs.size (Nat.le_succ r) le_rfl)
    th.output
  have hu := Calculus.lower (hy.regular.sub contDiff_id) (Nat.le_succ r)
  have dz := size_sub (hu.sub s₀) ((s₀.comp hf).sub s₀) err d
  change Size ((H:E → E)-id) r _
  rw [residual_eq eq]
  apply grow dz le_rfl
  have hi := mul_le_mul_of_nonneg_right th.lower th.pos
  unfold loss at hi
  linarith

end Critical.Low
