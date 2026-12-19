import PrefixIteration
import PrefixWitnessCorrection
/-!
# Finite graded Fourier fields and their actual evaluation
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L t H h R : ℝ} {N : ℕ}

abbrev Jet (ι : Type) [Fintype ι] := ℕ → Field ι

def nominal (H : ℝ) (N : ℕ) := ((N-1:ℕ):ℝ)*H

def table (X : Jet ι) (i : ι) : Witness.Series (ι → ℤ) ℂ := fun a => modes (X a) i

def total (t : ℝ) (N : ℕ) (X : Jet ι) := ∑ a ∈ Ico 1 N, t^a • X a

structure Effective (t H h R : ℝ) (N : ℕ) (X : Jet ι) : Prop where
  regular : ∀ a ∈ Ico 1 N, Regular (X a)
  fits : ∀ i, Witness.Fits t H h R N N (table X i)

structure Represents (t H h R : ℝ) (N : ℕ) (X : Jet ι) (g : Field ι) : Prop
    extends Effective t H h R N X where
  close : Near (t^N*R) g (omega (total t N X))

variable {X : Jet ι} {g : Field ι}

lemma nom_one (hH : 1 ≤ H) (hN : 2 ≤ N) : 1 ≤ nominal H N :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ N-1 by omega)) hH

omit [DecidableEq ι] in
lemma total_regular (t : ℝ) (hr : ∀ a ∈ Ico 1 N, Regular (X a)) :
    Regular (total t N X) := by
  constructor
  · unfold total
    rw [show (∑ a ∈ Ico 1 N, t^a • X a) = fun x => ∑ a ∈ Ico 1 N, t^a • X a x from
      funext fun x => by rw [Finset.sum_apply];rfl]
    exact ContDiff.sum (fun a ha => (contDiff_const (c:=t^a)).smul (hr a ha).smooth)
  · intro v x
    rw [total,Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha => by rw [Pi.smul_apply,Pi.smul_apply,(hr a ha).per v]

omit [DecidableEq ι] in
lemma total_modes (t : ℝ) (hr : ∀ a ∈ Ico 1 N, Regular (X a)) (i : ι) (k : ι → ℤ) :
    modes (total t N X) i k = Witness.body t N (table X i) k := by
  rw [total,modes_sum _ (fun a => t^a • X a) (fun a ha => continuous_const.smul (hr a ha).smooth.continuous)]
  exact Finset.sum_congr rfl fun a _ => modes_scale _ _ _ _

namespace Effective
variable (u : Effective t H h R N X)
include u

omit [DecidableEq ι] in
lemma layer (a : ℕ) (ha : a ∈ Ico 1 N) : Cube (a*H) (X a) :=
  ⟨u.regular a ha,fun i => (u.fits i a ha).2.2⟩

omit [DecidableEq ι] in
lemma cube (hH : 0 ≤ H) : Cube (nominal H N) (total t N X) := by
  refine ⟨total_regular t u.regular,fun i k hk => ?_⟩
  rw [total_modes t u.regular]
  exact (u.fits i).clear hH hk

omit [DecidableEq ι] in
lemma modes_bound (ht : 0<t) (hu : t≤1) (hr : 0≤R) (i : ι) (k : ι → ℤ) :
    ‖modes (total t N X) i k‖ ≤ N*(t*R) := by
  rw [total_modes t u.regular]
  apply Witness.body_bound (by positivity)
  intro a ha
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_of_le_one ht.le hu (by have := (mem_Ico.mp ha).1;omega)) ((u.fits i a ha).1 k)
    (norm_nonneg _) ht.le

lemma field (ht : 0<t) (hu : t≤1) (hr : 0≤R) (hH : 1 ≤ H) (hN : 2 ≤ N) :
    Small (t*(loss ι (nominal H N)*N*R)) (total t N X) := by
  apply ((u.cube (zero_le_one.trans hH)).low (nom_one hH hN)
    (by positivity : 0 ≤ N*(t*R)) (u.modes_bound ht hu hr)).mono
  exact le_of_eq (by ring)

lemma high (ht : 0<t) (hu : t≤1) (hr : 0≤R) (hH : 1 ≤ H) (hN : 2 ≤ N)
    (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (total t N X) x‖ ≤
      number ι (nominal H N) * (N*(t*R) * slope ι (nominal H N)^r) :=
  (u.cube (zero_le_one.trans hH)).high (nom_one hH hN) (by positivity)
    (u.modes_bound ht hu hr) x r

omit [DecidableEq ι] in
lemma enlarge {R' : ℝ} (ht : 0 ≤ t) (hr : R ≤ R') : Effective t H h R' N X :=
  ⟨u.regular,fun i a ha => Witness.Cut.enlarge ht hr (u.fits i a ha)⟩

end Effective
end HaefligerThurston.Prefix.Torus
