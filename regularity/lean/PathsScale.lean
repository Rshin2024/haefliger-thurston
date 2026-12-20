import PathsPlaceGrowth

/-!
# Additional outer exponents on a simultaneous family

The prescribed outer weight may grow faster than the counting weight.
We add it everywhere. Dominance by the compression level continues
to hold even on the infinitely many levels above a fixed outer row.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly.Rates Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

structure Scale (B : Batch τ L t R m a I) where
  α : I → ℝ
  L₀ : I → ℝ
  D : I → ℝ
  low : ∀ i, 0 ≤ L₀ i
  middle : ∀ i, 0 ≤ D i
  lower : L₀ ≤ α
  cap : D ≤ α
  fast : Dominates (fun i => L.weight.val (Tower.start (B.outer i))) α

def basic : B.Scale where
  α := 0
  L₀ := 0
  D := 0
  low _ := le_rfl
  middle _ := le_rfl
  lower := le_rfl
  cap := le_rfl
  fast _ _ := Eventually.of_forall fun _ => by rw [Pi.zero_apply,mul_zero];exact (L.positive _).le

def initialScale {V : Type} {α β γ : ThinArray.Weight V}
    (x : Placement.Linear.Initial.Stage α β γ) (f : I → V)
    (p : Tendsto f cofinite cofinite)
    (e : ∀ i, L.ρ (Tower.start (B.outer i))=x.level (f i)) : B.Scale where
  α := α.val ∘ f
  L₀ := x.scales.L.val ∘ f
  D := x.scales.D ∘ f
  low _ := x.scales.L.nonneg _
  middle _ := x.scales.D_nonneg _
  lower _ := x.scales.L_le _
  cap _ := x.scales.cap _
  fast M h := by
    filter_upwards [p.eventually (x.fast M h)] with i hi
    change _ ≤ (L.ρ _:ℝ)
    rw [e];exact hi

namespace Scale
variable {B} (s : B.Scale)

lemma nonneg (i : I) : 0≤s.α i := (s.low i).trans (s.lower i)

def weight : ThinArray.Weight B.Station where
  val d := B.packet.weight.val d+s.α d.1
  positive d := add_pos_of_pos_of_nonneg (B.packet.weight.positive d) (s.nonneg _)
  proper := B.packet.weight.proper.larger (fun _ => le_add_of_nonneg_right (s.nonneg _))

def placeWeight : ThinArray.Weight B.Place where
  val p := B.placeWeight.val p+s.α (B.owner p)
  positive p := add_pos_of_pos_of_nonneg (B.placeWeight.positive p) (s.nonneg _)
  proper := B.placeWeight.proper.larger (fun _ => le_add_of_nonneg_right (s.nonneg _))

lemma raised (d : B.Station) : B.packet.weight.val d ≤ s.weight.val d :=
  le_add_of_nonneg_right (s.nonneg _)

lemma raised_place (p : B.Place) : B.placeWeight.val p ≤ s.placeWeight.val p :=
  le_add_of_nonneg_right (s.nonneg _)

lemma bound (d : B.Station) : s.α d.1 ≤ s.weight.val d :=
  le_add_of_nonneg_left (B.packet.weight.positive d).le

lemma bound_place (p : B.Place) : s.α (B.owner p) ≤ s.placeWeight.val p :=
  le_add_of_nonneg_left (B.placeWeight.positive p).le

lemma outer_fast : Dominates B.packet.low (fun d : B.Station => s.α d.1) := by
  intro M h
  obtain ⟨C,b⟩ := ((eventually_cofinite.mp (s.fast M h)).image (fun i => M*s.α i)).exists_le
  filter_upwards [B.packet.witness.diverge.eventually (eventually_ge_atTop C)] with d hd
  by_cases e : M*s.α d.1 ≤ L.weight.val (Tower.start (B.outer d.1))
  · exact e.trans (L.monotone (growth Q) _ (Nat.zero_le _))
  exact (b _ ⟨d.1,e,rfl⟩).trans hd

lemma dominates : Dominates B.packet.low s.weight.val := by
  intro M h
  filter_upwards [s.outer_fast (2*M) (by positivity),B.packet.dominates (2*M) (by positivity)] with d u v
  change M*(B.packet.weight.val d+s.α d.1) ≤ B.packet.low d
  linarith

def take (f : U → B.Station) (h : Tendsto f cofinite cofinite) : ThinArray.Weight U :=
  s.weight.pull f h

lemma take_fast (f : U → B.Station) (h : Tendsto f cofinite cofinite) :
    Dominates (B.select f h).low (s.take f h).val :=
  fun M hM => h.eventually (s.dominates M hM)

end Scale
end HaefligerThurston.Paths.Batch
