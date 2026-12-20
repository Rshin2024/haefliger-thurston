import EvaluationCost
/-!
# Uniform calculus for all normalized input tuples and all widths

A generator has a single fixed loss L and an admissible scale independent
of the requested derivative orders. Allowing arbitrary prepaid derivatives
is what makes finite differentiation and later composition possible.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Width Metric
variable {ι J : Type} [Fintype ι] [DecidableEq ι]

structure Data (ι J : Type) [Fintype ι] where
  β : Param
  t : Param
  v : J → Fun ι
  inside : ∀ j, v j ∈ Smooth.ideal ι 1

abbrev Fam (ι J : Type) [Fintype ι] := Data ι J → Fun ι
def box (ι : Type) [Fintype ι] := closedBall (0:Space ι) 2

def On (H : ℝ) (r m : ℕ) (B : ℝ) (f : Fun ι) :=
  ∀ x ∈ box ι, At H r m B f x

def Low (p : Data ι J) (n : ℕ) := ∀ j, All 1 n 0 1 (p.v j)
def High (p : Data ι J) (H : ℝ) (r m : ℕ) (A : ℝ) := ∀ j, All H r m A (p.v j)
def SmallAt (p : Data ι J) (c : Param → ℝ) := p.t.val * c p.β ≤ 1

structure Test (p : Data ι J) (n : ℕ) (c : Param → ℝ) (H : ℝ) (r m : ℕ) (A : ℝ) : Prop where
  scale : SmallAt p c
  low : Low p n
  large : 1 ≤ H
  high : High p H (r+n) (m+n) A

def Uniform (n : ℕ) (c : Param → ℝ) (f : Fam ι J) :=
  ∀ r m : ℕ, ∀ A : ℝ, 0 ≤ A → ∃ b : Param → ℝ, Cheap b ∧
    ∀ (p : Data ι J) H, Test p n c H r m A → On H r m (b p.β) (f p)

def Tame (f : Fam ι J) := ∃ n c, Cheap c ∧ Uniform n c f

variable {p : Data ι J} {c b : Param → ℝ} {r n m a l q : ℕ} {H A : ℝ}
  {f g : Fam ι J}

omit [DecidableEq ι] in
lemma SmallAt.weaken (h : SmallAt p c) (e : ∀ w, b w ≤ c w) : SmallAt p b :=
  (mul_le_mul_of_nonneg_left (e p.β) p.t.property.1.le).trans h

lemma Low.down (h : Low p n) (e : a ≤ n) : Low p a :=
  fun j x => (h j x).down e

lemma Test.weaken (h : Test p n c H r m A) (hn : a ≤ n) (hc : ∀ w, b w ≤ c w)
    (hr : l+a ≤ r+n) (hm : q+a ≤ m+n) : Test p a b H l q A where
  scale := h.scale.weaken hc
  low := h.low.down hn
  large := h.large
  high j x := ((h.high j x).down hr).spend h.large hm

lemma Test.trim (h : Test p n c H r m A) (hn : a ≤ n) (hc : ∀ w, b w ≤ c w) :
    Test p a b H r m A := h.weaken hn hc (by omega) (by omega)

lemma Uniform.weaken (h : Uniform n c f) (hn : n ≤ a) (hc : ∀ w, c w ≤ b w) :
    Uniform a b f := by
  intro r m A ha
  obtain ⟨u, hu, e⟩ := h r m A ha
  exact ⟨u, hu, fun p H ht => e p H (ht.trim hn hc)⟩

lemma Tame.share (h : Tame f) (k : Tame g) :
    ∃ n c, Cheap c ∧ Uniform n c f ∧ Uniform n c g := by
  obtain ⟨n,c,hc,h⟩ := h
  obtain ⟨a,b,hb,k⟩ := k
  exact ⟨max n a, _, hc.add hb,
    h.weaken (le_max_left _ _) (fun w => le_add_of_nonneg_right (hb.nn w)),
    k.weaken (le_max_right _ _) (fun w => le_add_of_nonneg_left (hc.nn w))⟩

lemma Tame.add (h : Tame f) (k : Tame g) : Tame (f+g) := by
  obtain ⟨n,c,hc,hf,hg⟩ := h.share k
  refine ⟨n,c,hc,?_⟩
  intro r m A ha
  obtain ⟨a,hu,hu'⟩ := hf r m A ha
  obtain ⟨b,hv,hv'⟩ := hg r m A ha
  exact ⟨_,hu.add hv, fun p H ht x hx => (hu' p H ht x hx).add (hv' p H ht x hx)⟩

lemma Tame.mul (h : Tame f) (k : Tame g) : Tame (f*g) := by
  obtain ⟨n,c,hc,hf,hg⟩ := h.share k
  refine ⟨n,c,hc,?_⟩
  intro r m A ha
  obtain ⟨a,hu,hu'⟩ := hf r m A ha
  obtain ⟨b,hv,hv'⟩ := hg r m A ha
  exact ⟨_, (Cheap.const (by positivity : (0:ℝ) ≤ 2^r)).mul (hu.mul hv),
    fun p H ht x hx => (hu' p H ht x hx).mul (hv' p H ht x hx) ht.large⟩

lemma Tame.deriv (h : Tame f) (i : ι) : Tame (fun p => d i (f p)) := by
  obtain ⟨n,c,hc,h⟩ := h
  refine ⟨n+1,c,hc,?_⟩
  intro r m A ha
  obtain ⟨a,hu,e⟩ := h (r+1) (m+1) A ha
  exact ⟨a,hu,fun p H ht x hx => (e p H
    (ht.weaken (by omega) (fun _ => le_rfl) (by omega) (by omega)) x hx).deriv i⟩

lemma K_at (hH : 1 ≤ H) (r m : ℕ) {u b : ℝ} (hu : |u| ≤ b) (x : Space ι) :
    At H r m b (K ι u) x := by
  intro l _
  refine le_trans ?_ (le_mul_of_one_le_right ((abs_nonneg _).trans hu) (one_le_pow₀ hH))
  cases l with
  | nil => exact hu
  | cons i l =>
    rw [jet_cons, show d i (K ι u) = 0 from K_flat _ _]
    simpa [jet] using (abs_nonneg _).trans hu

lemma Tame.scalar {u : Data ι J → ℝ} (hc : Cheap c) (h : ∀ p, |u p| ≤ c p.β) :
    Tame (fun p => K ι (u p)) := by
  refine ⟨0,_,Cheap.const le_rfl,?_⟩
  intro r m A _
  exact ⟨_,hc,fun p _ ht x _ => K_at ht.large r m (h p) x⟩

lemma Tame.time (ι J : Type) [Fintype ι] [DecidableEq ι] :
    Tame (fun p : Data ι J => K ι p.t.val) :=
  Tame.scalar (Cheap.const zero_le_one) (fun p => by rw [abs_of_pos p.t.property.1];exact p.t.property.2)

lemma Tame.input (ι : Type) [Fintype ι] [DecidableEq ι] (j : J) :
    Tame (fun p : Data ι J => p.v j) := by
  refine ⟨0,_,Cheap.const le_rfl,?_⟩
  intro r m A ha
  exact ⟨_,Cheap.const ha,fun p H ht x _ => ht.high j x⟩

end HaefligerThurston.Evaluation
