import FullSlotDevelopment

/-!
# An additive total step on arrays of finite-slot chains

The event operators can be chosen at a common weight on each lane.
The total step agrees with the compressed seed on the original input,
and its highest present horizontal slice is the signed vertical
differential. Squaring on all admissible chains is a separate issue.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Fourier.Vertical Smooth Sheets Filter Assembly
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {Q : Round.Plan ι p} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m r n b : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m b I)

abbrev physicalArray := B.Station → Slot.Develop.chains ι

def physicalStep (f : B.Event → Slot.Develop.chains ι →+ Slot.Develop.chains ι) :
    B.physicalArray →+ B.physicalArray where
  toFun x q := sign _ (B.height q) ((Slot.Develop.localModel ι).d (x q)) +
    ∑ e ∈ B.incoming q, B.amount e • f e (x (B.src e))
  map_zero' := by ext q;simp
  map_add' x y := by
    funext q
    simp only [Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
    abel

lemma physical_diagonal (f : B.Event → Slot.Develop.chains ι →+ Slot.Develop.chains ι)
    (x : B.physicalArray) (q : B.Station) (h : ∀ d, B.height q < B.height d → x d = 0) :
    B.physicalStep f x q = sign _ (B.height q) ((Slot.Develop.localModel ι).d (x q)) := by
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro e he
  have ee : B.height q < B.height (B.src e) := by
    rw [← B.mem_incoming.mp he,← B.gain_eq]
    omega
  rw [h _ ee,map_zero,smul_zero]

namespace Scale
variable {B} (s : B.Scale) (g : B.Good n)

def totalStep := B.physicalStep (s.operate g)

theorem compressed_total (hn : 0 < n) : s.totalStep g B.compressed = B.compressedSeed :=
  s.physical_boundary g hn

lemma total_diagonal (x : B.physicalArray) (q : B.Station)
    (h : ∀ d, B.height q < B.height d → x d = 0) :
    s.totalStep g x q = sign _ (B.height q) ((Slot.Develop.localModel ι).d (x q)) :=
  B.physical_diagonal _ x q h

end Scale
end HaefligerThurston.Paths.Batch
