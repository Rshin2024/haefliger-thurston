import FourierWordEstimate
/-!
# The high estimate for every actual coefficient of the transferred rows

The exponent on the low allowance is independent of the requested
spatial order. The cost retains the precise power H^r and adds only
the same-order high norm of the raw inputs.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Pool Wall.Tuples.Cluster
open HaefligerThurston.Refinement.Tuples

def highExponent (ι : Type) [Fintype ι] [DecidableEq ι] (n k : ℕ) :=
  exponent ι n ^ k + Fintype.card ι

def highPrice (ι : Type) [Fintype ι] (n k r : ℕ) (A : ℝ) :=
  Tame.fee r (max 3 A) (2^k) * (1+derivativeCost ι (n+2) (r+1))

namespace Schedule
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G) (raw : Set G)
    {h : I → ℕ} {k j m r p l M : ℕ}
    {B : Labels h p} {Y : Matrix (shape (F ι H n)) h} {u : Y.Filler}

lemma word_cost (s : Schedule ι H n) (k r : ℕ) (A : ℝ) {D : ℝ} (hd : 0≤D) :
    s.wordBound k r A D ≤ highPrice ι n k r A *
      (D + s.t * s.R ^ highExponent ι n k * H.val^(r+1)) := by
  have ht := s.pos
  have hr := s.limits.large
  have hh := H.property
  have hc := cost_nn ι (n+2) (r+1)
  have h₁ : s.flowBound k (r+1) ≤ derivativeCost ι (n+2) (r+1) *
      (s.t * s.R ^ highExponent ι n k * H.val^(r+1)) := by
    rw [flowBound,bound,highExponent,pow_add s.R,pow_add H.val]
    calc
      _ = (derivativeCost ι (n+2) (r+1) * s.t * s.R ^ exponent ι n ^ k *
            H.val^(r+1)) * H.val^Fintype.card ι := by ring
      _ ≤ (derivativeCost ι (n+2) (r+1) * s.t * s.R ^ exponent ι n ^ k *
            H.val^(r+1)) * s.R^Fintype.card ι :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hh) s.limits.allowance _)
          (by positivity)
      _ = _ := by ring
  rw [wordBound,highPrice,mul_assoc (Tame.fee ..)]
  apply mul_le_mul_of_nonneg_left _ (Tame.fee_nn (by positivity) _ _)
  linarith [mul_nonneg hc hd,show 0 ≤ s.t*s.R^highExponent ι n k*H.val^(r+1) by positivity]

def High (k : ℕ) (g : G) :=
  ∀ (r : ℕ) (A D : ℝ), 0≤D → InputBound π raw (r+1) A D →
    torusGauge (π.selected g) (r+1) ≤ highPrice ι n k r A *
      (D + s.t * s.R ^ highExponent ι n k * H.val^(r+1))

def Controlled (B : Labels h p) (k l : ℕ) (z : I →₀ Normal G) :=
  z ∈ graded (shape G) h l ∧
  ∃ (i : I) (w : List G), B.ok k i ∧ w.length ≤ 2^k+1 ∧ 0 < w.length ∧
    (∀ g ∈ w, s.Word π raw k g ∧ s.High π raw k g) ∧
    (∀ g ∈ w, ∀ j ∈ w, s.Coherent π (k+1) g j) ∧ z = Finsupp.single i (simplex w)

variable [Nonempty ι]
lemma controlled (e : s.Live k) {z : I →₀ Normal G} (v : s.Resolved π raw B k l z) :
    s.Controlled π raw B k l z := by
  obtain ⟨a,i,w,hb,hw,hp,hg,hj,hz⟩ := v
  refine ⟨a,i,w,hb,hw,hp,?_,hj,hz⟩
  intro g h
  refine ⟨hg g h,fun r A D hd hi => ?_⟩
  exact (s.word_gauge π e hd hi (hg g h) (hj g h g h).left).trans (s.word_cost _ _ A hd)

theorem high_transfer
    (d : (s.formal.pool (poly M)).rows B Y.row r)
    (f : (s.formal.pool (poly M)).fast B Y u j)
    (e : l < p) {z : I →₀ Normal G} (g : Terms (s.RawItem π raw B k l) m z)
    (clock : s.Live (max (k+rowCost r p+3) (k+fillCost r j p)+1)) :
    Terms (s.Controlled π raw B (k+rowCost r p+3) (l-1))
      (m * allowance M (k+rowCost r p+3)) ((transfer (π.evaluate s.t) Y).d z) ∧
    Terms (s.Controlled π raw B (k+fillCost r j p) (l+1))
      (m * allowance M (k+fillCost r j p))
      ((transfer_fill (π.evaluate s.t) Y (π.sectionAt H n s.t) u).value l z) := by
  obtain ⟨a,b⟩ := s.signed_transfer π raw d f e g clock
  exact ⟨a.relax (fun _ => s.controlled π raw (s.live_mono (by omega) clock)),
    b.relax (fun _ => s.controlled π raw (s.live_mono (by omega) clock))⟩

end Schedule
end HaefligerThurston.Fourier
