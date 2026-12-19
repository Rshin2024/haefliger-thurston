import FourierMixDesign
/-!
# From the current measured state to a signed old alphabet

The old actors and small inputs use the measured norms of the current
state. Only new preliminary letters require separate raw bounds.
Inverses are included at the same order, including the zero-th norm.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Real
open scoped Topology
universe v

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {n k K i D m r h A : ℕ} {U V : Set (Lifts ι)}
  {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}
  {z : Profile} {c : ℕ→ℝ} {θ α β W δ : ℝ}

def threshold (z : Profile) (D : ℕ) := min (1/2) (chart (2*z.len D)/2)

lemma threshold_pos (z : Profile) (D : ℕ) : 0 < threshold z D :=
  lt_min (by norm_num) (half_pos (chart_pos _))

lemma threshold_le (z : Profile) (D : ℕ) : threshold z D ≤ 1/2 := min_le_left _ _

def both (U : Set (Lifts ι)) := {g | g∈U ∨ g⁻¹∈U}

omit [DecidableEq ι] in
lemma both_signed (U : Set (Lifts ι)) : Signed (both U) :=
  fun g u => u.elim (fun h => Or.inr (by rwa [inv_inv])) Or.inl

def signedCost (ι : Type) [Fintype ι] (c : ℕ→ℝ) (r : ℕ) := inversePrice ι r*c r

structure Base (X : Bootstrap.Tower t) (i : ℕ) (U : Set (Lifts ι))
    (δ : ℝ) (c : ℕ→ℝ) : Prop where
  small : ∀ g∈U, torusGauge g 1 ≤ δ
  high : ∀ g∈U, ∀ r, t.r₀≤r → torusGauge g r ≤ c r * rawBase X i r

omit [DecidableEq ι] in
lemma Base.union (a : Base X i U δ c) (b : Base X i V δ c) : Base X i (U∪V) δ c :=
  ⟨fun g h => h.elim (a.small g) (b.small g),fun g h => h.elim (a.high g) (b.high g)⟩

lemma Base.alphabet (a : Base X i U (threshold z D) c) (hc : ∀ r, 0 ≤ c r)
    (ht : ∀ r, t.r₀≤r → reserve ι n z D (signedCost ι c) r ≤ X.c r) :
    Alphabet X i (both U) n z D (signedCost ι c) := by
  have h (r) : 1 ≤ inversePrice ι r := one_le_two.trans (inversePrice_ge _ _)
  have e := min_le_right ((1:ℝ)/2) (chart (2*z.len D)/2)
  change threshold z D ≤ _ at e
  refine ⟨both_signed U,fun r => mul_nonneg (zero_le_one.trans (h r)) (hc r),ht,?_,?_⟩
  · intro g hg
    rcases hg with v|v
    · linarith [a.small g v,chart_pos (2*z.len D)]
    · have hu := a.small g⁻¹ v
      have hf := reverse_first (hu.trans (threshold_le z D))
      rw [inv_inv] at hf
      linarith
  · intro g hg r hr
    rw [signedCost,mul_assoc]
    rcases hg with v|v
    · have he := a.high _ v r hr
      exact he.trans (le_mul_of_one_le_left ((Tame.gauge_nn _ _).trans he) (h r))
    · have he := inverse_linear ((a.small _ v).trans (threshold_le z D)) (a.high _ v r hr)
      rwa [inv_inv] at he

variable {E : Type v} {B : Problem ι E} {a : Bootstrap.Seed t E} {s : Bootstrap.Stage E}

omit [DecidableEq ι] in
theorem measured (hz : i=0 → s=a.start)
    (u : B.Input a A α i s) (w : B.Low a h β θ δ i s) (hc : ∀ r, 1 ≤ c r)
    (ha : 0≤α) (hd : exp (-α*a.T₀) ≤ δ) :
    Base (a.view s) i (B.old s.payload ∪ B.tiny s.payload) δ c := by
  constructor
  · rintro g (hg|hg)
    · exact w.chart _ hg
    · have ht : a.T₀ ≤ time a i := (time_start a).symm.le.trans
        (time_mono a (Nat.zero_le _))
      exact (u.fine _ hg).trans ((exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr ha))).trans hd)
  · intro g hg r hr
    apply (u.norms g hg r hr).trans
    have e := one_le_exp_iff.mpr (mul_nonneg t.Cnn ((a.view s).time_pos i).le)
    apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans (base_one (a.view s) i r)) (hc r))
    rw [rawBase,view_M hz]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (add_nonneg zero_le_one (s.nn r)) e)

def assembled (B : Problem ι E) (s : Bootstrap.Stage E) (V : Set (Lifts ι)) :=
  both (B.old s.payload ∪ B.tiny s.payload ∪ V)

theorem assemble (hz : i=0 → s=a.start)
    (u : B.Input a A α i s) (w : B.Low a h β θ (threshold z D) i s)
    (hc : ∀ r, 1 ≤ c r) (ha : 0≤α) (hd : exp (-α*a.T₀) ≤ threshold z D)
    (hv : Base (a.view s) i V (threshold z D) c)
    (ht : ∀ r, t.r₀≤r → reserve ι n z D (signedCost ι c) r ≤ a.c r) :
    Alphabet (a.view s) i (assembled B s V) n z D (signedCost ι c) :=
  ((measured hz u w hc ha hd).union hv).alphabet (fun r => zero_le_one.trans (hc r)) ht

end HaefligerThurston.Fourier.Tower.Mix
