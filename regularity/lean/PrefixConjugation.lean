import PrefixClip
/-!
# Transporting a witness in the fixed nominal algebra

The older map is left unchanged. The assumptions concern its two first
derivatives, its displacement and a numerical inequality for the tail
constant at each active grade. The same output works for every symmetry.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t H h R A B : ℝ}
  {a N d : ℕ} {X : Jet ι} {g : Field ι} {Y : Lift (standard ι)}

def enlarged (ι : Type) [Fintype ι] (A h : ℝ) := 4*Real.sqrt (Fintype.card ι)*A*h

def cutoffAt (ι : Type) [Fintype ι] (A h : ℝ) (a : ℕ) := 2*A*euclid ι (a*h)

lemma twice (ι : Type) [Fintype ι] (A h : ℝ) (a : ℕ) :
    2*cutoffAt ι A h a = a*enlarged ι A h := by
  unfold cutoffAt euclid enlarged;ring

def carried (Y : Lift (standard ι)) (A h : ℝ) (X : Jet ι) : Jet ι := fun a =>
  select (2*cutoffAt ι A h a) (forward Y (clip h X a))

def newCost (ι : Type) [Fintype ι] (H R A : ℝ) (N : ℕ) :=
  A*overhead ι H R N

structure Passage (Y : Lift (standard ι)) (d N : ℕ) (A B t H h R : ℝ) : Prop where
  ht : 0<t
  hu : t≤1
  hr : 0≤R
  hH : 1≤H
  hh : 1≤h
  low : h≤H
  hN : 2≤N
  ha : 1≤A
  hb : 0≤B
  head : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A
  back : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A
  hd : Fintype.card ι < d
  high : Evaluation.Frechet (d+1) B Y.moved
  fit : enlarged ι A h ≤ H
  tail : ∀ a ∈ Ico 1 N, tailFactor ι d A B (a*h) (cutoffAt ι A h a) ≤ t^(N-1)
  time : loss ι (nominal H N)*(t*(loss ι (nominal H N)*N*newCost ι H R A N)) ≤ 1/2

namespace Passage
variable (u : Passage Y d N A B t H h R)
include u

lemma overhead : 0 ≤ Torus.overhead ι H R N := overhead_nn ι (zero_le_one.trans u.hH) u.hr _

lemma cost_nn : 0 ≤ newCost ι H R A N := mul_nonneg (zero_le_one.trans u.ha) u.overhead

lemma cost_ge : R ≤ newCost ι H R A N := by
  have h := (basic ι (zero_le_one.trans (nom_one u.hH u.hN))).1
  exact (le_mul_of_one_le_left u.hr h).trans (le_mul_of_one_le_left u.overhead u.ha)

lemma enlarged_nn : 0 ≤ enlarged ι A h := by
  have ha := u.ha
  have hh := u.hh
  unfold enlarged;positivity

lemma layer (a : ℕ) (X : Jet ι) : Cube (a*enlarged ι A h) (carried Y A h X a) := by
  have he := u.enlarged_nn
  rw [carried,twice]
  exact select_cube (by positivity) _

lemma effective (w : Effective t H h R N X) :
    Effective t H (enlarged ι A h) (newCost ι H R A N) N (carried Y A h X) := by
  refine ⟨fun a _ => (u.layer a X).toRegular,fun i a ha => ?_⟩
  have he := forward_low Y (zero_le_one.trans u.ha) u.head
    (clipped_low u.hH u.hN (zero_le_one.trans u.hh) u.low u.hr w ha)
  have hz := u.cost_nn
  have ht := u.ht
  refine ⟨select_mon _ he i,fun k hk => ?_,fun k hk => ?_⟩
  · rw [table,(u.layer a X).vanish i k hk,norm_zero];positivity
  · exact (u.layer a X).vanish i k
      ((mul_le_mul_of_nonneg_left u.fit (Nat.cast_nonneg a)).trans_lt hk)

lemma shift {v : Space ι} (hy : Commutes v Y.h) (w : Effective t H h R N X)
    (hw : ∀ a ∈ Ico 1 N, Invariant v (X a)) (ha : a ∈ Ico 1 N) :
    Invariant v (carried Y A h X a) := by
  have he := select_invariant (a*h) (w.regular a ha).per (hw a ha)
  have e := (clip_layer (zero_le_one.trans u.hh) X a).toRegular
  exact select_invariant _ (forward_regular Y e).per (forward_inv Y he hy)

lemma layer_error [Nonempty ι] (w : Effective t H h R N X) (ha : a ∈ Ico 1 N) :
    Near (t^(N-a)*(Fintype.card ι*Torus.overhead ι H R N))
      (forward Y (clip h X a)) (carried Y A h X a) := by
  have hl : 1 ≤ (a:ℝ)*h := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (mem_Ico.mp ha).1) u.hh
  have hc := clip_layer (zero_le_one.trans u.hh) X a
  have hb := clipped_low u.hH u.hN (zero_le_one.trans u.hh) u.low u.hr w ha
  apply (transport Y hl u.ha u.hb u.overhead u.head u.back u.hd u.high hc hb
    (le_refl (cutoffAt ι A h a))).mono
  rw [mul_left_comm (t^(N-a)) (Fintype.card ι:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right ((u.tail a ha).trans
    (pow_le_pow_of_le_one u.ht.le u.hu (by have := (mem_Ico.mp ha).1;omega))) u.overhead

lemma total_error [Nonempty ι] (w : Effective t H h R N X) :
    Near (t^N*(N*(Fintype.card ι*Torus.overhead ι H R N)))
      (forward Y (total t N (clip h X))) (total t N (carried Y A h X)) := by
  rw [forward_total]
  exact total_near u.ht.le (mul_nonneg (Nat.cast_nonneg _) u.overhead)
    (fun _ ha => u.layer_error w ha)

end Passage
end HaefligerThurston.Prefix.Torus
