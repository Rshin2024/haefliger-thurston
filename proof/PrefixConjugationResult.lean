import PrefixConjugation
/-!
# Actual conjugate witnesses at the prescribed radius

Only the approximating generators need to have small Lipschitz constant.
The older conjugating map itself is not approximated at any step.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t H h R A B : ℝ}
  {N d : ℕ} {X : Jet ι} {g : Field ι} {Y : Lift (standard ι)}

def conjugateCost (ι : Type) [Fintype ι] (H R A : ℝ) (N : ℕ) :=
  newCost ι H R A N + A*(R+2*(N*overhead ι H R N)) +
    2*(N*(Fintype.card ι*overhead ι H R N))

namespace Passage
variable (u : Passage Y d N A B t H h R)
include u

lemma enlarged_cost : newCost ι H R A N ≤ conjugateCost ι H R A N := by
  have a := u.ha
  have b := u.hr
  have c := u.overhead
  unfold conjugateCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma small_lip {Z : Jet ι} {r : ℝ} (w : Effective t H r (newCost ι H R A N) N Z) :
    Lip (1/2) (total t N Z) :=
  ((w.cube (zero_le_one.trans u.hH)).lip (nom_one u.hH u.hN)
    (w.field u.ht u.hu u.cost_nn u.hH u.hN)).mono u.time

lemma first (w : Represents t H h R N X g) :
    Near (t^N*(A*(R+2*(N*Torus.overhead ι H R N))))
      (conjugate Y g) (omega (forward Y (total t N (clip h X)))) := by
  have hc := total_regular t (X:=clip h X) (N:=N)
    (fun a _ => (clip_layer (zero_le_one.trans u.hh) X a).toRegular)
  have hm := total_regular t w.regular
  have e := clip_total u.ht.le u.hH u.hN (zero_le_one.trans u.hh) u.low u.hr w.toEffective
  have hl := u.small_lip (w.toEffective.enlarge u.ht.le u.cost_ge)
  have he := (hc.stable_one hm hl e.symm).symm
  rw [omega_conjugate Y hc]
  exact (conjugate_near Y (zero_le_one.trans u.ha) u.head (w.close.trans he)).mono
    (le_of_eq (by ring))

theorem represents [Nonempty ι] (w : Represents t H h R N X g) :
    Represents t H (enlarged ι A h) (conjugateCost ι H R A N) N
      (carried Y A h X) (conjugate Y g) := by
  have hw := u.effective w.toEffective
  have hc := total_regular t (X:=clip h X) (N:=N)
    (fun a _ => (clip_layer (zero_le_one.trans u.hh) X a).toRegular)
  have he := (forward_regular Y hc).stable_one (total_regular t hw.regular) (u.small_lip hw)
    (u.total_error w.toEffective)
  refine ⟨hw.enlarge u.ht.le u.enlarged_cost,?_⟩
  apply ((u.first w).trans he).mono
  unfold conjugateCost
  linarith [mul_nonneg (pow_nonneg u.ht.le N) u.cost_nn]

end Passage
end HaefligerThurston.Prefix.Torus
