import FourierMixFeasible
/-!
# Exact bridge from a ready stage to integral local contraction

The local old width is logarithmically normalized by W. Its current
bound and the tower radius suffice for the whole finite price schedule.
Both actual diameter conclusions below are at the original clock T.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples.Bridge Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n k j K M l i D p m r d h L : ℕ} {U : Set (Lifts ι)}
  {a b : Actual ι} {f : Bool} {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}
  {z : Profile} {P : Wall.Price} {c : ℕ→ℝ} {θ α β W : ℝ}

def tariff (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Profile) (D M L : ℕ) :=
  price (degree ι n p z D) M L

def carry (t : Bootstrap.Parameters) := (t.N-1)/t.κ

lemma carry_value (X : Bootstrap.Tower t) (i : ℕ) :
    fine X i (carry t) = exp (-(t.N-1)*X.T i) := by
  rw [fine,X.geometric,←mul_assoc,neg_mul,carry,div_mul_cancel₀ _ t.κpos.ne']

namespace Design
variable (v : Design ι t n d k h p z D α β θ W)

def setup (v : Design ι t n d k h p z D α β θ W) (ok : X.Ready i) :
    Schedule ι (Tower.radius X i) n := schedule n ok v.radius ∅

theorem consume (ok : X.Ready i) (u : Recipe ι n p z)
    (a₀ : Alphabet X i U n z D c) (ht : Early t α β θ (X.T 0))
    (w : log (2+(L:ℝ))/W ≤ X.w i) :
    ∃ y : Permit (v.setup ok) U z (tariff ι n p z D (X.H i) L) D p,
      Output ok v.radius (carry t) y := by
  have he : log (2+(L:ℝ)) ≤ W*X.T i := by
    rw [mul_comm];exact (div_le_iff₀ v.width).mp (w.trans ok.width)
  have hn : carry t*t.κ + 1 ≤ ((n+2:ℕ):ℝ) := by
    rw [carry,div_mul_cancel₀ _ t.κpos.ne',sub_add_cancel,v.precision]
  have hs : Cut.offset ι 0 ≤ t.s := by
    have g := v.offset;unfold Cut.offset at *;omega
  have hp := ht.old.mono (by linarith [t.εpos,v.radius]) (X.time_mono (Nat.zero_le i))
  exact complete ok v.radius v.precision hn hs u a₀ v.fit v.clock v.finite hp
    (first_price ..) (walk_bound ok he v.walk)

end Design
namespace Output
omit [Nonempty ι]
variable {ok : X.Ready i} {e : t.ε≤θ} {v : Permit (schedule n ok e ∅) U z P D p}

lemma fine_edge (u : Output ok e (carry t) v) (hi : m≤D) (y : v.guard.scale.near m true a b) :
    torusGauge (quotient a b) 1 ≤ exp (-(t.N-1)*X.T i) := by
  rw [←carry_value X i];exact u.comparison hi y

lemma coarse_edge (u : Output ok e α v) (hi : m≤D) (y : v.guard.scale.near m f a b) :
    torusGauge (quotient a b) 1 ≤ exp (-X.T i/3) :=
  (u.comparison hi (v.guard.scale.weak y)).trans (comparison_to_motion _ _)

lemma coarse_vertex (u : Output ok e α v) (hi : m≤D) (y : v.guard.scale.near m f a 1) :
    torusGauge (pick a) 1 ≤ exp (-X.T i/3) := by
  rw [←quotient_one];exact u.coarse_edge hi y

lemma signed (u : Output ok e α v) (hi : m≤D) (y : v.guard.scale.near m f a b) :
    (torus ι).ρ (pick a) = a ∧ (torus ι).ρ (quotient a b) = a*b⁻¹ ∧
      torusGauge (pick a) 1 ≤ 1/4 ∧ torusGauge (quotient a b) 1 ≤ target X i α f := by
  have g := v.guard.final hi y
  have w := u.comparison hi y
  exact ⟨g.left.projection,by rw [quotient,map_mul,map_inv,g.left.projection,g.right.projection],
    v.guard.safe _ g.left.word,w⟩

end Output
end HaefligerThurston.Fourier.Tower.Mix
