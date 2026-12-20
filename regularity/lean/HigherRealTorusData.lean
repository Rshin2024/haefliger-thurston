import HigherRealTorusTemplates
import AffinePlotLifts
import PrefixTorusHigh
import PrefixTorusStability

/-!
# A uniform differential calculus for periodic inputs

Coefficients are controlled on every bounded spatial set, so coordinates
belong to the ring. Periodic coefficients automatically have global
bounds. The spatial loss and time threshold precede all requested orders.
-/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Prefix.Phase Evaluation Metric
open scoped ContDiff

variable {ι J : Type} [Fintype ι] [DecidableEq ι]

structure Data (ι J : Type) [Fintype ι] where
  t : Width.Param
  v : J → Fun ι
  per : ∀ j, Periodic (standard ι) (v j).val

abbrev Family (ι J : Type) [Fintype ι] := Data ι J → Fun ι
def Low (p : Data ι J) (n : ℕ) := ∀ j, All 1 n 0 1 (p.v j)
def High (p : Data ι J) (H : ℝ) (r m : ℕ) (A : ℝ) := ∀ j, All H r m A (p.v j)

structure Test (p : Data ι J) (n : ℕ) (δ H : ℝ) (r m : ℕ) (A : ℝ) : Prop where
  time : p.t.val ≤ δ
  low : Low p n
  large : 1 ≤ H
  high : High p H (r+n) (m+n) A

def Uniform (n : ℕ) (δ : ℝ) (f : Family ι J) :=
  ∀ r m : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : Data ι J) H, Test p n δ H r m A → ∀ x : Space ι,
      ‖x‖ ≤ B → At H r m C (f p) x

def Tame (f : Family ι J) := ∃ n δ, 0 < δ ∧ Uniform n δ f

variable {p : Data ι J} {n a l q r m : ℕ} {δ ε A H : ℝ} {f g : Family ι J}

lemma Low.down (h : Low p n) (e : a ≤ n) : Low p a :=
  fun j x => (h j x).down e

lemma Test.weaken (h : Test p n δ H r m A) (hn : a ≤ n) (he : δ ≤ ε)
    (hr : l+a ≤ r+n) (hm : q+a ≤ m+n) : Test p a ε H l q A where
  time := h.time.trans he
  low := h.low.down hn
  large := h.large
  high j x := ((h.high j x).down hr).spend h.large hm

lemma Test.trim (h : Test p n δ H r m A) (hn : a ≤ n) (he : δ ≤ ε) :
    Test p a ε H r m A := h.weaken hn he (by omega) (by omega)

lemma Test.base (ht : p.t.val ≤ δ) (hl : Low p (r+n)) (m : ℕ) :
    Test p n δ 1 r m 1 :=
  ⟨ht, hl.down (by omega),le_rfl,fun j x => at_one (hl j x) _⟩

lemma Uniform.weaken (h : Uniform n δ f) (hn : n ≤ a) (he : ε ≤ δ) :
    Uniform a ε f := by
  intro r m A ha B
  obtain ⟨C,hC,e⟩ := h r m A ha B
  exact ⟨C,hC,fun p H ht => e p H (ht.trim hn he)⟩

lemma Tame.share (h : Tame f) (k : Tame g) :
    ∃ n δ, 0 < δ ∧ Uniform n δ f ∧ Uniform n δ g := by
  obtain ⟨n,d,hd,h⟩ := h
  obtain ⟨a,b,hb,k⟩ := k
  exact ⟨max n a,min d b,lt_min hd hb,h.weaken (le_max_left _ _) (min_le_left _ _),
    k.weaken (le_max_right _ _) (min_le_right _ _)⟩

lemma Tame.add (h : Tame f) (k : Tame g) : Tame (f+g) := by
  obtain ⟨n,d,hd,hf,hg⟩ := h.share k
  refine ⟨n,d,hd,?_⟩
  intro r m A ha B
  obtain ⟨C,hC,c⟩ := hf r m A ha B
  obtain ⟨E,hE,e⟩ := hg r m A ha B
  exact ⟨_,add_nonneg hC hE,fun p H ht x hx => (c p H ht x hx).add (e p H ht x hx)⟩

lemma Tame.mul (h : Tame f) (k : Tame g) : Tame (f*g) := by
  obtain ⟨n,d,hd,hf,hg⟩ := h.share k
  refine ⟨n,d,hd,?_⟩
  intro r m A ha B
  obtain ⟨C,hC,c⟩ := hf r m A ha B
  obtain ⟨E,hE,e⟩ := hg r m A ha B
  exact ⟨2^r*(C*E),by positivity,fun p H ht x hx =>
    (c p H ht x hx).mul (e p H ht x hx) ht.large⟩

lemma Tame.deriv (h : Tame f) (i : ι) : Tame (fun p => Evaluation.d i (f p)) := by
  obtain ⟨n,d,hd,h⟩ := h
  refine ⟨n+1,d,hd,?_⟩
  intro r m A ha B
  obtain ⟨C,hC,e⟩ := h (r+1) (m+1) A ha B
  exact ⟨C,hC,fun p H ht x hx => (e p H
    (ht.weaken (by omega) le_rfl (by omega) (by omega)) x hx).deriv i⟩

lemma regular_bound (r : ℕ) (B : ℝ) (f : Fun ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ B → At 1 r 0 C f x := by
  induction r generalizing f with
  | zero =>
    obtain ⟨c,hc⟩ := (isCompact_closedBall (0:Space ι) B).exists_bound_of_continuousOn
      (smooth f).continuous.continuousOn
    refine ⟨max c 0,le_max_right _ _,fun x hx l hl => ?_⟩
    rw [List.length_eq_zero_iff.mp (by omega : l.length = 0),jet_nil,one_pow,mul_one]
    rw [← Real.norm_eq_abs]
    exact (hc x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  | succ r ih =>
    choose c hc e using fun i => ih (Evaluation.d i f)
    obtain ⟨a,ha⟩ := (isCompact_closedBall (0:Space ι) B).exists_bound_of_continuousOn
      (smooth f).continuous.continuousOn
    refine ⟨max a 0 + ∑ i, c i,add_nonneg (le_max_right _ _) (Finset.sum_nonneg
      (fun i _ => hc i)),fun x hx l hl => ?_⟩
    rw [one_pow,mul_one]
    cases l with
    | nil =>
      rw [jet_nil,← Real.norm_eq_abs]
      exact ((ha x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hc i))
    | cons i l =>
      rw [jet_cons]
      have h := e i x hx l (by simpa using hl)
      rw [one_pow,mul_one] at h
      exact h.trans ((Finset.single_le_sum (f:=c) (fun j _ => hc j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (le_max_right _ _)))

lemma Tame.fixed (J : Type) (f : Fun ι) : Tame (fun _ : Data ι J => f) := by
  refine ⟨0,1,zero_lt_one,?_⟩
  intro r m A _ B
  obtain ⟨C,hC,e⟩ := regular_bound r B f
  refine ⟨C,hC,fun p H ht x hx l hl => ?_⟩
  have t := e x hx l hl
  rw [one_pow,mul_one] at t
  exact t.trans (le_mul_of_one_le_right hC (one_le_pow₀ ht.large))

lemma Tame.time (ι J : Type) [Fintype ι] [DecidableEq ι] :
    Tame (fun p : Data ι J => K ι p.t.val) := by
  refine ⟨0,1,zero_lt_one,fun r m A _ B => ⟨1,zero_le_one,?_⟩⟩
  intro p H ht x _
  exact K_at ht.large r m (by rw [abs_of_pos p.t.property.1];exact p.t.property.2) x

lemma Tame.input (ι : Type) [Fintype ι] [DecidableEq ι] (j : J) :
    Tame (fun p : Data ι J => p.v j) :=
  ⟨0,1,zero_lt_one,fun _ _ _ ha _ => ⟨_,ha,fun _ _ ht x _ => ht.high j x⟩⟩

end HaefligerThurston.TorusCalc
