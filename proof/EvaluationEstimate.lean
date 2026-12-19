import EvaluationLocal
/-!
# From uniform congruence to high and low norm inequalities

The existential loss and the smallness threshold precede all choices of
spatial order. In the low-norm estimate only r+L derivatives are needed.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
open Width (Param)
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {n r m : ℕ} {H B : ℝ}

omit [DecidableEq ι] in
lemma K_pow (a : ℝ) (n : ℕ) : (K ι a)^n = K ι (a^n) := by
  apply Subtype.ext; funext x
  exact map_pow (value x) (K ι a) n

lemma jet_K_mul (f : Fun ι) (x : Space ι) (l : List ι) (a : ℝ) :
    jet (K ι a * f) x l = a * jet f x l := by
  rw [jet, word_mul (K_flat _), map_mul, value_K];rfl

lemma At.scale {x : Space ι} {f : Fun ι} (h : At H r m B f x) (a : ℝ) :
    At H r m (|a| * B) (K ι a*f) x := by
  intro l hl
  rw [jet_K_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h l hl) (abs_nonneg _)

lemma At.divide {x : Space ι} {f : Fun ι} {a : ℝ} (ha : 0 < a)
    (h : At H r m (a*B) f x) : At H r m B (K ι a⁻¹*f) x := by
  have h' := h.scale a⁻¹
  rwa [abs_of_pos (inv_pos.mpr ha), inv_mul_cancel_left₀ ha.ne'] at h'

theorem uniform_high (f : R ι J) :
    ∃ L c, Cheap c ∧ ∀ h : ℕ, ∃ b, Cheap b ∧
    ∀ (p : Data ι J) M, 1 ≤ M → SmallAt p c → Low p L → High p 1 (h+L) 0 M →
      On 1 h 0 (b p.β * M) (f.val p) := by
  obtain ⟨L,c,hc,e⟩ := (show Tame f.val from f.property)
  refine ⟨L,c,hc, fun h => ?_⟩
  obtain ⟨b,hb,q⟩ := e h 0 (8^(h*h)) (by positivity)
  refine ⟨b,hb,fun p M hM hs hl hh => ?_⟩
  obtain ⟨H,hH,hp,he⟩ := choose_scale (ι:=ι) hM h
  have ht : Test p L c H h 0 (8^(h*h)) :=
    ⟨hs,hl,hH,fun j => by simpa using he _ L (hl j) (hh j)⟩
  intro x hx
  exact discard_weight hH (hb.nn _) hp (by omega) (q p H ht x hx)

theorem quantitative {f g : R ι J} (h : Cong (time ι J) n f g) :
    ∃ L c, Cheap c ∧ ∀ h : ℕ, ∃ b, Cheap b ∧
    ∀ (p : Data ι J) M, 1 ≤ M → SmallAt p c → Low p L → High p 1 (h+L) 0 M →
      On 1 h 0 (p.t.val^n * (b p.β * M)) (f.val p - g.val p) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨L,c,hc,e⟩ := uniform_high w
  refine ⟨L,c,hc,fun r => ?_⟩
  obtain ⟨b,hb,q⟩ := e r
  refine ⟨b,hb,fun p M hM hs hl hh x hx => ?_⟩
  have h' := congrArg (atData p).hom hw
  rw [map_sub, map_mul, map_pow] at h'
  change f.val p - g.val p = (K ι p.t.val)^n * w.val p at h'
  rw [h', K_pow]
  simpa only [abs_of_pos (pow_pos p.t.property.1 n)]
    using (q p M hM hs hl hh x hx).scale (p.t.val^n)

theorem low_error {f g : R ι J} (h : Cong (time ι J) n f g) :
    ∃ L a : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : Data ι J, p.t.val * p.β.val⁻¹^a ≤ δ → Low p (r+L) →
      On 1 r 0 (p.t.val^n * (C * p.β.val⁻¹^k)) (f.val p - g.val p) := by
  obtain ⟨L,c,hc,e⟩ := quantitative h
  obtain ⟨D,hD,a,hd⟩ := hc.2
  refine ⟨L,a,1/(D+1),by positivity,fun r => ?_⟩
  obtain ⟨b,hb,q⟩ := e r
  obtain ⟨C,hC,k,hk⟩ := hb.2
  refine ⟨k,C,hC,fun p hs hl x hx => ?_⟩
  have hin : SmallAt p c := by
    apply (mul_le_mul_of_nonneg_left (hd p.β) p.t.property.1.le).trans
    rw [le_div_iff₀ (by positivity)] at hs
    have hn := mul_nonneg p.t.property.1.le (zero_le_one.trans (one_le_pow₀
      (Cheap.width p.β) (n:=a)))
    linarith
  have hu := q p 1 le_rfl hin (hl.down (by omega)) hl x hx
  rw [mul_one] at hu
  exact hu.enlarge zero_le_one
    (mul_le_mul_of_nonneg_left (hk p.β) (pow_nonneg p.t.property.1.le _))

end HaefligerThurston.Evaluation
