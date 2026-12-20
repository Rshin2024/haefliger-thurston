import FourierMixDouble
/-!
# Ratio estimates for every accepted edge

Both signs of the raw alphabet are retained. At any active outer
level i≤D the same count budget of twice the final length suffices
for the two endpoints, their ratio and the second comparison.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b : Actual ι} {f : Bool} {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}
  {z : Profile} {P : Wall.Price}

def quotient (a b : Actual ι) := pick a * (pick b)⁻¹

omit [DecidableEq ι] in
lemma quotient_one (a : Actual ι) : quotient a 1 = pick a := by
  rw [quotient,pick_one,inv_one,mul_one]

lemma Edge.ratio (v : Edge s U k K f a b) (hs : Signed U) :
    Word s U k (2*K) (quotient a b) ∧
      Near (rate s f*s.bound k) (action (quotient a b)) id := by
  refine ⟨by rw [two_mul];exact v.left.word.mul (v.right.word.inv hs),?_⟩
  intro x
  have q := v.close (action (pick b)⁻¹ x)
  have h : action (pick b) (action (pick b)⁻¹ x) = x := by
    simpa using action_inv (pick b)⁻¹ x
  rw [h] at q
  exact q

lemma Guard.final (u : Guard s U z P D) (hi : i≤D) (v : u.scale.near i f a b) :
    Edge s U (z.level D) (z.len D) f a b :=
  (v hi).mono (z.inc hi) (z.grows hi)

lemma Guard.ratio (u : Guard s U z P D) (hi : i≤D) (v : u.scale.near i f a b) :
    Word s U (z.level D) (2*z.len D) (quotient a b) ∧
      Near (rate s f*s.bound (z.level D)) (action (quotient a b)) id :=
  (u.final hi v).ratio u.signed

variable [Nonempty ι]

def horizon (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (z : Profile) (D : ℕ) :=
  let k := z.level D
  let K := z.len D
  cost ι n k K + broadCost ι n k (2*K) + power ι n k (2*K) + highExponent ι n k

variable {θ α : ℝ}

structure Paid (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (z : Profile) (D : ℕ) (θ : ℝ) : Prop where
  base : θ*cost ι n (z.level D) (z.len D) ≤ 1
  broad : θ*broadCost ι n (z.level D) (2*z.len D) ≤ 1
  high : θ*highExponent ι n (z.level D) ≤ 1
  recover : θ*power ι n (z.level D) (2*z.len D) ≤ 1/2

lemma paid (hθ : 0≤θ) (h : θ*horizon ι n z D ≤ 1/2) : Paid ι n z D θ := by
  have hh (q : ℕ) (e : q≤horizon ι n z D) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) hθ).trans h
  have hv (q : ℕ) (e : q≤horizon ι n z D) :=
    (hh _ e).trans (by norm_num : (1:ℝ)/2≤1)
  unfold horizon at *
  dsimp only at *
  exact ⟨hv _ (by omega),hv _ (by omega),hv _ (by omega),hh _ (by omega)⟩

def target (X : Bootstrap.Tower t) (m : ℕ) (α : ℝ) (f : Bool) :=
  if f then fine X m α else coarse X m

lemma price_time (ok : X.Ready m) (e : t.ε≤θ) (h : Paid ι n z D θ)
    (carry : α*t.κ+1 ≤ ((n+2:ℕ):ℝ)) (f : Bool) :
    rate (schedule n ok e (∅:Set (Space ι))) f *
      Tower.allowance X m θ^power ι n (z.level D) (2*z.len D) ≤ target X m α f := by
  cases f
  · exact coarse_bound X m h.recover
  · exact fine_bound X m h.recover carry

lemma Guard.diameter (ok : X.Ready m) (e : t.ε≤θ)
    (u : Guard (schedule n ok e ∅) U z P D) (v : Paid ι n z D θ)
    (hr : t.N = ((n+2:ℕ):ℝ)) (carry : α*t.κ+1 ≤ ((n+2:ℕ):ℝ))
    (a₀ : Account X m U (2*z.len D))
    (h₂ : ∀ f∈U, torusGauge f 1 ≤ 3 ∧ torusGauge f 2 ≤ Tower.allowance X m θ)
    (hi : i≤D) (y : u.scale.near i f a b) :
    torusGauge (quotient a b) 1 ≤ target X m α f := by
  let s := schedule n ok e (∅ : Set (Space ι))
  obtain ⟨w,q⟩ := u.ratio hi y
  have he : s.t*s.R^cost ι n (z.level D) (z.len D) ≤ 1 := paid_clock _ _ v.base
  have ht : accuracy X m ≤ s.t^((n+2)*2) := (accuracy_pow hr).le
  exact (w.first a₀ (mesh ok e hr ∅) ht (paid_clock _ _ v.broad) (safe_clock he).1 h₂ q).trans
    (price_time ok e v carry f)

end HaefligerThurston.Fourier.Tower.Mix
