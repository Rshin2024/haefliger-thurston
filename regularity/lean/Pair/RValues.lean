import Pair.RTheory
import Pair.CSignal
import Pair.ARiesz

/-! # Simultaneous choices of the scalar representatives
Every column and tensor index is represented on the same limiting space.
The equality of tied coefficients is collected over the finitely many indices. -/
noncomputable section
namespace HTPair.R
open MeasureTheory Filter

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {w : World d G Y μ} {a : G →* Maps d}

namespace Theory

def tests (T : Theory w a) (i : Fin d.p) :
    ATest μ w.tie (hyperfilter ℕ) (T.U i) where
  tag := w.tag
  weight := w.weight
  bound := w.bound
  equiv := w.tie_equiv
  tag_eq := w.tag_eq
  stable := T.stable i
  add := T.add i
  smul := T.smul i
  gram b c W V := by simpa only [ite_true] using (T.gram i i b c W V)

theorem values [Countable G] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [BorelSpace Y] [IsFiniteMeasure μ] (T : Theory w a) :
    Nonempty (Values T) := by
  let V (g : G) (i : Fin d.p) (j : Ind d) :=
    Classical.choice (A_riesz (T.tests i) ((T.uniform g).signal j))
  refine ⟨{
    V := fun g i y b j => (V g i j).V b y
    V_meas := fun g i b j => (V g i j).meas b
    mem := fun g i b j => (V g i j).mem b
    integrable := fun g i b j => ((V g i j).mem b).integrable (by norm_num)
    pair := fun g i b j => (V g i j).pair b
    V_tie := ?_
    energy := fun g i j => (V g i j).energy }⟩
  intro g i b c
  have he := ae_all_iff.mpr fun j : Ind d => (V g i j).tied b c
  filter_upwards [he] with y hy
  exact fun hb => funext fun j => hy j hb

end Theory
end HTPair.R
