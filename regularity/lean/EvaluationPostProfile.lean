import EvaluationPostWords
/-!
# Removing the derivative loss at fixed polynomial cost

The unsmoothed estimate at order r+L becomes a smoothed estimate using
only the input through r. All r use the same L, low threshold and time
exponent. The kernel does not depend on this loss.
-/
noncomputable section
namespace HaefligerThurston.Post
open Smooth Width Evaluation Filter Rapid
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {G F : Family ι} {n m : ℕ}

def Lost (G : Family ι) :=
  ∃ L c, Cheap c ∧ ∀ r : ℕ, ∃ b, Cheap b ∧
    ∀ (p : Batch ι) M, 1 ≤ M → Low (data p) L → SmallAt (data p) c →
      High (data p) 1 (r+L) 0 M → gauge (G p) r ≤ b p.w * M

def Price (B : ℕ → Param → ℝ) := ∀ r, Cheap (B r)

def Pays (d : ℕ) (B : ℕ → Param → ℝ) (p : Batch ι) (g : Diff (Space ι)) :=
  ∀ r : ℕ, ∀ M : ℝ, 1 ≤ M → High (data p) 1 r 0 M →
    gauge g r ≤ B r p.w * p.u.val⁻¹^d * M

def Paid (G : Family ι) :=
  ∃ d B, Price B ∧ ∀ᶠ p in near ι, Pays d B p (G p)

lemma Paid.one (ι : Type) [Fintype ι] [DecidableEq ι] : Paid (1 : Family ι) := by
  refine ⟨0,fun _ _ => 0,fun _ => Cheap.const le_rfl,Eventually.of_forall ?_⟩
  intro p r M _ _
  change gauge (1:Diff (Space ι)) r ≤ _
  rw [gauge_one,zero_mul,zero_mul]

lemma high_down {p : Batch ι} {M : ℝ} (h : High (data p) 1 n 0 M)
    (hl : Low (data p) m) (hM : 1 ≤ M) : High (data p) 1 (max n m) 0 M := by
  rcases le_total m n with e|e
  · rw [max_eq_left e];exact h
  · rw [max_eq_right e]
    exact fun j x => (hl j x).enlarge zero_le_one hM

variable [Nonempty ι]

def smooth (P : Device (Space ι)) (n : ℕ) (G : Family ι) : Family ι :=
  fun p => P.smoothDiff n p.u (G p)

lemma smooth_paid (P : Device (Space ι)) (n : ℕ) (h : Lost G) : Paid (smooth P n G) := by
  obtain ⟨L,c,hc,q⟩ := h
  choose b hb hv using q
  let B := fun r w => P.cost n (min L r) * b (r-L) w
  refine ⟨L,B,fun r => (Cheap.const (P.cost_nn ..)).mul (hb _), ?_⟩
  filter_upwards [low_later ι L,time_later ι hc] with p hl ht
  intro r M hM hhigh
  have hu := high_down hhigh hl hM
  have h1 := hv (r-L) p M hM hl ht (by rw [show r-L+L=max r L by omega]; exact hu)
  have h2 := P.high (G p) n (r-L) (min L r) p.u
  rw [show r-L+min L r=r by omega] at h2
  have h3 := pow_le_pow_right₀ (Cheap.width p.u) (min_le_left L r)
  have h4 := P.cost_nn n (min L r)
  apply h2.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h3 h4) h1 (gauge_nn ..)
    (mul_nonneg h4 (zero_le_one.trans (one_le_pow₀ (Cheap.width p.u))))).trans
  unfold B
  exact le_of_eq (by ring)

lemma smooth_low (P : Device (Space ι)) (n : ℕ) (h : Decay 1 G) :
    Decay 1 (smooth P n G) := by
  intro r
  apply ((h r).scale (P.cost_nn n 0)).mono
  exact Eventually.of_forall fun p => by
    have e := P.high (G p) n r 0 p.u
    rw [Nat.add_zero,pow_zero,mul_one] at e
    exact e

omit [Nonempty ι] in
lemma ready (P : Device (Space ι)) (n : ℕ) (h : Decay 1 G) :
    ∀ᶠ p in near ι, P.Ready n (G p) :=
  ((h 1).scale (P.cost_nn n 0)).small le_rfl (by norm_num)

lemma smooth_gap (P : Device (Space ι)) (n : ℕ) (h : Decay 1 G) :
    Gap n G (smooth P n G) := by
  intro r
  refine ⟨_,Cheap.const zero_le_one,?_⟩
  filter_upwards [ready P n h,h.low (r+n)] with p hp hl
  have e := P.change hp p.u r
  have he : Rapid.act (G p) - Rapid.act (smooth P n G p) =
      move (G p) - move (P.smoothDiff n p.u (G p)) := by
    unfold smooth move
    exact (sub_sub_sub_cancel_right ..).symm
  rw [he,one_mul]
  exact e.mono le_rfl (mul_le_of_le_one_right (pow_nonneg p.u.property.1.le _) hl)

lemma smooth_same (P : Device (Space ι)) (hn : 0 < n) (h : Decay 1 G) :
    Same n G (smooth P n G) := Same.of_gap hn h (smooth_gap P n h)

end HaefligerThurston.Post
