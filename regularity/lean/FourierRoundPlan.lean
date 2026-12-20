import FourierRoundState
/-!
# A single numerical plan for paired transitions
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open Real Wall.Tuples.Paired Center
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {t : Bootstrap.Parameters}
  {seed : Bootstrap.Seed t (Frame ι)} {st : Bootstrap.Stage (Frame ι)}


structure Plan (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : Bootstrap.Parameters) where
  n : ℕ
  p : ℕ
  d : ℕ
  h : ℕ
  D : ℕ
  z : Mix.Profile
  α : ℝ
  β : ℝ
  θ : ℝ
  W : ℝ
  W₀ : ℝ
  count : ℕ
  graph : ℕ
  precision : ℕ
  coef : ℝ
  size : ℝ
  raw : ℕ→ℝ
  below : d < p
  levels : depth p d ≤ D
  order : 2 ≤ α
  budget : Mix.Design ι t n p 0 h p z D α β θ W
  recipe : Mix.Recipe ι n p z
  initial : 4^d ≤ z.len 0
  globalPos : 0<W₀
  positive : 0≤coef
  rawOne : ∀ r, 1≤raw r
  two : 2≤graph
  vertices : ((p+1:ℕ):ℝ)^2 ≤ size
  tight : 1+(Initial.width graph d:ℝ)*W₀+((n+2:ℕ):ℝ) ≤ precision
  growth : (widthExponent p count D:ℝ) ≤ t.d
  reserve : widthCost p D (slope ι n p z D) W W₀ coef ≤ t.A

namespace Plan
variable (Q : Plan ι t)

def live (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι)) (m : ℕ) (st : Bootstrap.Stage (Frame ι)) :=
  Current seed m st (2^Q.D) Q.p Q.d Q.W Q.W₀ Q.α

structure Start (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι)) : Prop where
  early : Early t Q.α Q.β Q.θ seed.T₀
  budget : Budget (2^Q.D*Q.p) (Mix.threshold Q.z Q.D) seed.T₀
  coarse : 9^Q.d*(1:ℝ) ≤ exp seed.T₀
  fine : Initial.gain Q.size Q.d ≤ exp seed.T₀
  high : ∀ r, t.r₀≤r →
    Mix.reserve ι Q.n Q.z Q.D (Mix.signedCost ι Q.raw) r ≤ seed.c r

def alphabet (f : Frame ι) (V : Set (Lifts ι)) := Mix.both (f.actors ∪ V)

def price (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι))
    (m : ℕ) (st : Bootstrap.Stage (Frame ι)) :=
  Mix.tariff ι Q.n Q.p Q.z Q.D ((seed.view st).H m) st.payload.localWidth

def allowed (Q : Plan ι t) (ok : (seed.view st).Ready m) (V : Set (Lifts ι)) :=
  Mix.Permit (Q.budget.setup ok) (alphabet st.payload V) Q.z (Q.price seed m st) Q.D Q.p

lemma live.enter (u : Q.live seed m st) (start : Q.Start seed)
    (hz : m=0 → st=seed.start) (ok : (seed.view st).Ready m)
    {V : Set (Lifts ι)} (v : Mix.Base (seed.view st) m V (Mix.threshold Q.z Q.D) Q.raw) :
    ∃ y : Q.allowed ok V, Mix.Output ok Q.budget.radius (Mix.carry t) y := by
  have a := (u.raw hz start.budget Q.rawOne).union v
  have hv := a.alphabet (n:=Q.n) (fun r => zero_le_one.trans (Q.rawOne r)) start.high
  have ht : Early t Q.α Q.β Q.θ ((seed.view st).T 0) := by
    change Early _ _ _ _ (t.κ^0 * seed.T₀)
    rw [pow_zero,one_mul];exact start.early
  exact Q.budget.consume ok Q.recipe hv ht (u.fits hz).local_le

lemma two_power (Q : Plan ι t) : 2 ≤ Q.size := by
  have he := Q.below
  have h : (2:ℝ) ≤ ((Q.p+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ Q.p+1)
  exact (by norm_num : (2:ℝ)≤2^2).trans ((pow_le_pow_left₀ (by norm_num) h 2).trans Q.vertices)

lemma price_le (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι)) (m : ℕ)
    (st : Bootstrap.Stage (Frame ι)) :
    st.payload.localWidth ≤ (Q.price seed m st).w 0 := tariff_width ..

end Plan

end HaefligerThurston.Fourier.Tower.Round
