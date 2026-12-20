import PathsCarrierEvents
import FourierVerticalOffer

/-!
# Uniform estimates on words of original actors

The size of each original leg is limited by the chosen collar
tolerance. Enlarging the fixed budget makes all words of length
at most p small enough for the horizontal slit stages.
-/

noncomputable section
namespace HaefligerThurston.Paths.Offer
open Fourier Fourier.Graph Fourier.Tower Smooth Localize
open AffinePlot AffinePlot.Sheets
open scoped Classical Diagram ContDiff RealInnerProductSpace

variable {ι J : Type} [Fintype ι] {p t m n : ℕ} {R : Gauge.Rates}

/-- Replace only the uniform order-one bound by the actual per-leg bound. -/
def initial (p t : ℕ) (R : Gauge.Rates) : Gauge.Rates :=
  {R with small := Localize.tolerance p t, nn := (Localize.tolerance_pos ..).le}

def rates (p t : ℕ) (R : Gauge.Rates) := (initial p t R).atDepth p

def Ready (p t : ℕ) :=
  3^p * Localize.tolerance p t ≤ min (1/8) (Fourier.Vertical.allowance p)

lemma small (h : Ready p t) (R : Gauge.Rates) :
    (rates p t R).small ≤ 1/8 ∧ (rates p t R).small ≤ Fourier.Vertical.allowance p := by
  rw [rates,Gauge.Rates.small_depth]
  exact le_min_iff.mp h

lemma available (p : ℕ) : ∃ t₀, ∀ t, t₀≤t → Ready p t := by
  have e : 0 < min (1/8) (Fourier.Vertical.allowance p) := by
    unfold Fourier.Vertical.allowance
    have a := Fourier.Slot.Boxes.width_pos p
    positivity
  obtain ⟨t₀,h⟩ := exists_nat_gt ((3:ℝ)^p*Graph.band p/min (1/8) (Fourier.Vertical.allowance p))
  refine ⟨t₀,fun t a => ?_⟩
  rw [Ready,Localize.tolerance,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have v := (div_lt_iff₀ e).mp h
  exact v.le.trans (by
    rw [mul_comm _ (2*((t:ℝ)+1))]
    exact mul_le_mul_of_nonneg_right
      (by linarith [(Nat.cast_le (α:=ℝ)).mpr a,Nat.cast_nonneg (α:=ℝ) t]) e.le)

lemma depth (h : Ready p t) (R : Gauge.Rates) (b : m≤p) :
    ((initial p t R).atDepth m).small ≤ 1/8 :=
  ((initial p t R).mono b).low.trans (small h R).1

lemma gate_one (D : Localize.Gate ι p t) (i : ℕ) : D.scale i ≤ 1 :=
  (D.anti (Nat.zero_le i)).trans (D.small.small 0 (Nat.zero_le _)).unit

lemma nested {σ η : Localize.Label ι p} (h : σ.Edge η) :
    σ.symmetry ≤ η.symmetry := by
  apply Submodule.orthogonal_le
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact Center.Supports.orthogonal.mp (h.sym _ σ.supports) _ x.property

variable {S : Set (Space ι)} {F G : Model ι (Fin (m+1))}
  {g h : Point m → Lifts ι} {d : ℝ}

structure Actual (S : Set (Space ι)) (R : Gauge.Rates) (d : ℝ)
    (F : Model ι (Fin (m+1))) (g : Point m → Lifts ι) : Prop where
  covers : ∀ q, (torus ι).ρ (g q) = sample F id q
  bounded : ∀ q, Gauge.Actor S R (g q)
  valid : FiniteSlot.Valid (fun q => (g q).val)
  varies : Gauge.Varies d (R.joint m) g (g (corner 0))

lemma Actual.weaken {T : Gauge.Rates} (e : Actual S R d F g) (u : R.Le T) (hd : 0≤d) :
    Actual S T d F g :=
  ⟨e.covers,fun q => (e.bounded q).up u,e.valid,e.varies.mono hd (u.joint _)⟩

lemma Actual.unit (S : Set (Space ι)) (R : Gauge.Rates) (m : ℕ) (hd : 0≤d) :
    Actual S R d (Manual.one ι (Fin (m+1))) (fun _ => 1) := by
  refine ⟨fun _ => map_one (torus ι).ρ,fun _ => Gauge.Actor.one _ _,FiniteSlot.Valid.one,?_⟩
  rw [Gauge.Varies];simp only [sub_self]
  exact Gauge.Extension.zero hd (R.ja _)

lemma Actual.mul (a : Actual S R d F g) (v : Actual S R d G h)
    (lo : R.small≤1/8) (hd : 0≤d) (hi : d≤1) :
    Actual S R.grow d (Manual.follow F G) (fun q => h q*g q) := by
  refine ⟨?_,fun q => (v.bounded q).mul (a.bounded q) lo,v.valid.mul a.valid,?_⟩
  · intro q;rw [map_mul,v.covers,a.covers];rfl
  have e := v.varies.mul a.varies hi (R.ja m)
    (v.bounded (corner 0)).high (a.bounded (corner 0)).high
  exact e.mono hd (fun _ => (le_max_right _ _).trans (le_max_left _ _))

end HaefligerThurston.Paths.Offer
