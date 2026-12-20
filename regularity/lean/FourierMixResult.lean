import FourierMixDiameter
/-!
# Local contraction, all-order height and two diameters on one clock

The profile, cost exponent and radius ratio are fixed before the
bootstrap search. The alphabet conditions concern individual old
letters, including their signs, at the start of a change of basis.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n k j K M l i D p m r : ℕ} {U : Set (Lifts ι)}
  {a b : Actual ι} {f : Bool} {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}
  {z : Profile} {P : Wall.Price} {c : ℕ→ℝ} {θ α : ℝ}

def reserve (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (z : Profile)
    (D : ℕ) (c : ℕ→ℝ) (r : ℕ) :=
  max (fees ι (2*z.len D) c r) (fee ι n (2*z.len D) r (c r))

structure Alphabet (X : Bootstrap.Tower t) (i : ℕ) (U : Set (Lifts ι)) (n : ℕ) (z : Profile)
    (D : ℕ) (c : ℕ→ℝ) : Prop where
  signed : Signed U
  nonneg : ∀ r, 0≤c r
  tax : ∀ r, t.r₀≤r → reserve ι n z D c r ≤ X.c r
  small : ∀ g∈U, torusGauge g 1 ≤ chart (2*z.len D)
  high : ∀ g∈U, ∀ r, t.r₀≤r → torusGauge g r ≤ c r * rawBase X i r

omit [Nonempty ι] in
lemma Alphabet.raw (u : Alphabet X i U n z D c) : Raw X i (2*z.len D) c U :=
  ⟨u.nonneg,fun _ e => (le_max_left _ _).trans (u.tax _ e),u.small,u.high⟩

lemma Alphabet.height (ok : X.Ready i) (e : t.ε≤θ)
    (u : Alphabet X i U n z D c) (v : Paid ι n z D θ)
    {g : Lifts ι} (a : Word (schedule n ok e ∅) U (z.level D) (2*z.len D) g)
    (hr : t.r₀≤r) : torusGauge g r ≤ X.upper i r := by
  let s := schedule n ok e (∅ : Set (Space ι))
  have he : s.t*s.R^cost ι n (z.level D) (z.len D) ≤ 1 := paid_clock _ _ v.base
  have h := a.high (safe_clock he).1 u.raw hr (paid_clock _ _ v.high)
  have hc := (le_max_right _ _).trans (u.tax r hr)
  have ha := (zero_le_one.trans (base_one X i r))
  have hd := Real.one_le_exp_iff.mpr (mul_nonneg t.Cnn (X.time_pos i).le)
  apply h.trans
  apply (mul_le_mul_of_nonneg_right hc (add_nonneg ha (pow_nonneg (Nat.cast_nonneg _) _))).trans
  rw [Bootstrap.Tower.upper,mul_assoc,rawBase,mul_add (Real.exp _) (1+X.M i r)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg (X.H i)) r) hd)) (X.cnn _)

structure Output (ok : X.Ready i) (e : t.ε≤θ) (α : ℝ)
    (u : Permit (schedule n ok e ∅) U z P D p) : Prop where
  local_control : Scale.Local (contraction (schedule n ok e (∅ : Set (Space ι))))
    u.guard.scale (assigned (schedule n ok e (∅ : Set (Space ι))) z D p) p
  comparison : ∀ {m f a b}, m≤D → u.guard.scale.near m f a b →
    torusGauge (quotient a b) 1 ≤ target X i α f
  high : ∀ {m f a b}, m≤D → u.guard.scale.near m f a b → ∀ r, t.r₀≤r →
    torusGauge (quotient a b) r ≤ X.upper i r ∧ torusGauge (pick a) r ≤ X.upper i r

theorem complete (ok : X.Ready i) (e : t.ε≤θ)
    (hr : t.N = ((n+2:ℕ):ℝ)) (carry : α*t.κ+1 ≤ ((n+2:ℕ):ℝ))
    (hs : Cut.offset ι 0 ≤ t.s) (u : Recipe ι n p z)
    (a : Alphabet X i U n z D c) (h : room ι n (z.level D) ≤ t.F)
    (clock : θ*horizon ι n z D ≤ 1/2)
    (hn : Need 0 (-θ) t.gross 1 (t.r₀-1)) (ht : Tower.Paid 0 (-θ) (X.T i) (t.r₀-1))
    (price : reserved ι n p z D (X.H i) ≤ P.w 0)
    (walk : ((2*P.w D+2:ℕ):ℝ) ≤ Tower.allowance X i θ) :
    ∃ v : Permit (schedule n ok e ∅) U z P D p, Output ok e α v := by
  have q := paid (t.εpos.le.trans e) clock
  have v := ready ok e hr hs u a.signed a.raw h q.base price walk
  have hc : Account X i U (2*z.len D) := ⟨ok,hs,_,_,le_rfl,a.raw⟩
  have hm := Raw_second a.raw ok e (by have := z.one D;omega) hn ht
  refine ⟨v,v.local_control,fun hi y =>
    Guard.diameter ok e v.guard q hr carry hc hm hi y,?_⟩
  intro m f g j hi y r h₀
  have r₁ := (v.guard.ratio hi y).1
  have r₂ := (v.guard.final hi y).left.word
  exact ⟨a.height ok e q r₁ h₀,a.height ok e q (r₂.mono le_rfl (by omega)) h₀⟩

end HaefligerThurston.Fourier.Tower.Mix
