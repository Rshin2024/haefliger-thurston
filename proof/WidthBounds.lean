import JetFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Moderate families with one additional inverse power of the width
per partial derivative. The base power may depend on the family alone. -/
noncomputable section
namespace HaefligerThurston.Width
open Filter Metric Topology
open scoped ContDiff
open HaefligerThurston.Jets

abbrev Param := Set.Ioc (0:ℝ) 1
abbrev Family (ι : Type) [Fintype ι] := Param → Smooth.Fun ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev base (ι : Type) [Fintype ι] [DecidableEq ι] := family Param (Smooth.chart ι)
def ev (p : Param) (x : Smooth.Space ι) (f : Family ι) : ℝ :=
  Smooth.value x (f p)

def Bound (b : ℕ) (f : Family ι) :=
  ∀ K : Set (Smooth.Space ι), IsCompact K → ∃ c : ℝ, 0 ≤ c ∧
    ∀ p : Param, ∀ x ∈ K, |ev p x f| * p.val^b ≤ c

def UpTo : ℕ → ℕ → Family ι → Prop
  | 0, b, f => Bound b f
  | n+1, b, f => Bound b f ∧ ∀ i, UpTo n (b+1) ((base ι).d i f)

def Growth (b : ℕ) (f : Family ι) := ∀ n, UpTo n b f

variable {a b n : ℕ} {f g : Family ι}

omit [DecidableEq ι] in
lemma Bound.weaken (h : Bound a f) (e : a ≤ b) : Bound b f := by
  intro K hk
  obtain ⟨c,hc,t⟩ := h K hk
  refine ⟨c,hc,fun p x hx => ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p.property.1.le p.property.2 e) (abs_nonneg _)) (t _ _ hx)

omit [DecidableEq ι] in
lemma Bound.add (h : Bound a f) (k : Bound a g) : Bound a (f+g) := by
  intro K hk
  obtain ⟨c,hc,u⟩ := h K hk
  obtain ⟨d,hd,v⟩ := k K hk
  refine ⟨c+d,add_nonneg hc hd,fun p x hx => ?_⟩
  change |ev p x f + ev p x g| * p.val^a ≤ _
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg p.property.1.le _)).trans ?_
  rw [add_mul];exact add_le_add (u p x hx) (v p x hx)

omit [DecidableEq ι] in
lemma Bound.mul (h : Bound a f) (k : Bound b g) : Bound (a+b) (f*g) := by
  intro K hk
  obtain ⟨c,hc,u⟩ := h K hk
  obtain ⟨d,hd,v⟩ := k K hk
  refine ⟨c*d,mul_nonneg hc hd,fun p x hx => ?_⟩
  change |ev p x f * ev p x g| * p.val^(a+b) ≤ _
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (u p x hx) (v p x hx) (mul_nonneg (abs_nonneg _) (pow_nonneg p.property.1.le _)) hc

lemma UpTo.weaken (h : UpTo n a f) (e : a ≤ b) : UpTo n b f := by
  induction n generalizing a b f with
  | zero => exact Bound.weaken h e
  | succ n ih =>
    rw [UpTo] at h ⊢
    exact ⟨h.1.weaken e,fun i => ih (h.2 i) (by omega)⟩

lemma UpTo.add (h : UpTo n a f) (k : UpTo n a g) : UpTo n a (f+g) := by
  induction n generalizing a f g with
  | zero => exact Bound.add h k
  | succ n ih =>
    rw [UpTo] at h k ⊢
    exact ⟨h.1.add k.1, fun i => by rw [map_add];exact ih (h.2 i) (k.2 i)⟩

lemma UpTo.mul (h : UpTo n a f) (k : UpTo n b g) : UpTo n (a+b) (f*g) := by
  induction n generalizing a b f g with
  | zero => exact Bound.mul h k
  | succ n ih =>
    have down {u : Family ι} {m : ℕ} (hu : UpTo (n+1) m u) : UpTo n m u := by
      clear h k ih
      induction n generalizing m u with
      | zero => rw [UpTo] at hu;exact hu.1
      | succ n j =>
        rw [UpTo] at hu ⊢
        exact ⟨hu.1,fun i => j (hu.2 i)⟩
    have hf := down h
    have hg := down k
    rw [UpTo] at h k ⊢
    refine ⟨h.1.mul k.1,fun i => ?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    apply UpTo.add
    · simpa only [Nat.add_assoc] using ih hf (k.2 i)
    · simpa only [show b+(a+1)=a+b+1 from by omega] using ih hg (h.2 i)

lemma Growth.next (h : Growth b f) (i : ι) : Growth (b+1) ((base ι).d i f) := by
  intro n
  have e := h (n+1)
  rw [UpTo] at e
  exact e.2 i

lemma Growth.add (h : Growth a f) (k : Growth b g) : Growth (max a b) (f+g) :=
  fun n => ((h n).weaken (le_max_left a b)).add ((k n).weaken (le_max_right a b))

lemma Growth.mul (h : Growth a f) (k : Growth b g) : Growth (a+b) (f*g) :=
  fun n => (h n).mul (k n)

end HaefligerThurston.Width
