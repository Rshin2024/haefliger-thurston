import FourierTowerRows
import BootstrapMargins
import BootstrapInterpolation
import BootstrapLevels
import BootstrapDiagonal
/-!
# The scalar bootstrap, instantiated uniformly across an arbitrary family

The underlying adaptive selection and dependent construction are those
of Bootstrap. The only array hypotheses concern the initial members.
In particular no higher order is assumed affordable at a later stage.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Assembly.Rates
open scoped Topology

variable {J : Type} {p : Bootstrap.Parameters}

lemma eventually_pairs {P : Row J → Prop}
    (rows : ∀ ν, ∀ᶠ i in atTop, P (ν,i)) (late : ∀ᶠ ν in cofinite, ∀ i, P (ν,i)) :
    ∀ᶠ q in cofinite, P q := by
  have h (ν : J) : {i | ¬ P (ν,i)}.Finite := by
    apply eventually_cofinite.mp;rw [Nat.cofinite_eq_atTop];exact rows ν
  have u := (eventually_cofinite.mp late).biUnion
    (fun ν _ => (h ν).image (fun i => (ν,i)))
  apply eventually_cofinite.mpr
  apply u.subset
  rintro ⟨ν,i⟩ hi
  exact Set.mem_iUnion₂.mpr ⟨ν,fun e => hi (e i),i,hi,rfl⟩

lemma stretch (p : Bootstrap.Parameters) : 2 ≤ p.κ := by
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h.le p.Bpos.le,p.rawMargin,p.highMargin,p.Nnn,p.Cnn]

structure Family (J : Type) (p : Bootstrap.Parameters) where
  X : J → Bootstrap.Tower p
  localStep : ∀ ν, (X ν).LocalBounds
  proper : Assembly.Rates.Proper (fun ν => (X ν).T 0)
  initial : ∀ r, p.r₀≤r → ∀ᶠ ν in cofinite, (X ν).Good 0 r
  size : Tendsto (fun ν => (X ν).w 0 / (X ν).T 0) cofinite (𝓝 0)

namespace Family
variable (f : Family J p)

def singleton (X : Bootstrap.Tower p) (h : X.LocalBounds) : Family Unit p where
  X _ := X
  localStep _ := h
  proper _ := Set.toFinite _
  initial _ _ := eventually_cofinite.mpr (Set.toFinite _)
  size := by rw [tendsto_def];exact fun _ _ => Set.toFinite _

def clock : Clock J where
  κ := p.κ
  first ν := (f.X ν).T 0
  stretch := Tower.stretch p
  unit ν := by linarith [(f.X ν).large]
  proper := f.proper

def T (q : Row J) := (f.X q.1).T q.2
def L (q : Row J) := (f.X q.1).L q.2
def H (q : Row J) := (f.X q.1).H q.2
def order (q : Row J) := (f.X q.1).order q.2
def width (q : Row J) := (f.X q.1).w q.2
def value (q : Row J) (r : ℕ) := (f.X q.1).M q.2 r
def upper (q : Row J) (r : ℕ) := (f.X q.1).upper q.2 r
def t (q : Row J) := exp (-f.T q)

lemma time (q : Row J) : f.T q = f.clock.T q := (f.X q.1).time_formula q.2
lemma time_eq : f.T = f.clock.T := funext f.time

lemma scale (q : Row J) : f.T (succ q) = p.κ * f.T q := (f.X q.1).geometric q.2
lemma pos (q : Row J) : 0 < f.T q := (f.X q.1).time_pos _
lemma large (q : Row J) : 2 ≤ f.T q := (f.X q.1).time_large _
lemma diverge : Tendsto f.T cofinite atTop := f.time_eq.symm ▸ f.clock.diverge

lemma ready (q : Row J) : (f.X q.1).Ready q.2 := (f.X q.1).all_ready (f.localStep _) _

lemma eventually_good {r : ℕ} (hr : p.r₀ ≤ r) :
    ∀ᶠ q : Row J in cofinite, (f.X q.1).Good q.2 r := by
  apply eventually_pairs
  · exact fun ν => (f.X ν).eventually_good (f.localStep _) hr
  · filter_upwards [f.initial r hr,f.proper.diverge.eventually (eventually_ge_atTop ((r:ℝ)*p.cost))]
      with ν h hc
    exact (f.X ν).preserve_initial (f.localStep _) h hc

lemma adaptive : Tendsto f.order cofinite atTop := by
  apply tendsto_atTop.mpr;intro r
  filter_upwards [f.eventually_good (le_max_left p.r₀ r)] with q h
  exact (le_max_right p.r₀ r).trans ((f.X q.1).order_ge h)

lemma gross_eventually {r : ℕ} (hr : p.r₀ ≤ r) :
    ∀ᶠ q in cofinite, f.upper q r ≤ exp (p.gross * f.T q) := by
  filter_upwards [f.eventually_good hr,f.diverge.eventually (eventually_ge_atTop ((r:ℝ)*p.cost))]
    with q h hc
  exact (f.X q.1).upper_of_good h hc

lemma gross_base (q : Row J) : f.upper q p.r₀ ≤ exp (p.gross * f.T q) :=
  (f.X q.1).upper_of_good (f.ready q).base
    ((f.X q.1).roundBase.trans ((f.X q.1).time_mono (Nat.zero_le _)))

theorem radius_small :
    Tendsto (fun q => log (f.H q : ℝ) / f.T q) cofinite (𝓝 0) := by
  have den : Tendsto (fun q => (↑(f.order q-p.s):ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat p.s).comp f.adaptive)
  have lim := (den.const_div_atTop p.D).add (f.diverge.const_div_atTop p.cost)
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun q => div_nonneg ((f.X q.1).h_nn q.2) (f.pos q).le) ?_
  exact Eventually.of_forall fun q =>
    (f.X q.1).h_ratio (f.ready q).selected.2.1 le_rfl

end Family
end HaefligerThurston.Fourier.Tower
