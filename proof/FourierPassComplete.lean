import FourierPassCount
/-!
# The measured current state produces its entire paired presentation
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Paired
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {α : Bootstrap.Parameters}
  {Q₀ : Round.Plan ι α}
  {seed : Bootstrap.Seed α (Round.Frame ι)} {st : Bootstrap.Stage (Round.Frame ι)}
  {S : TorusJets.Schedule b Q₀.d} {u : Route S Q₀.precision}


theorem presentation (e : Estimate u) (h : Begin u seed) (c : Counts u) :
    Q₀.Preliminary seed := by
  intro m st hz live ok
  have clk := h.current m
  obtain ⟨w,z,A,hw,hz',eq,card,edge⟩ := e.preliminary h.start hz live ok clk
  have hb := e.base h hz
  obtain ⟨g,hg⟩ := Round.Plan.live.enter Q₀ live h.start hz ok hb
  let B := Prelim.Run.cost u.deck st.payload.localWidth st.payload.width
  refine ⟨{
    letters := u.letters seed m st
    graph := Prelim.graph A
    pairs := z
    boundary := -w
    a := B
    b := B
    bounds := hb
    tested := Route.presented clk edge
    vertices := c.card live.taller card
    coupled := hz'
    exact := ?_
    correction := correction clk ok hg hw
    count := c.length live.taller }⟩
  rw [←eq,map_sub,map_neg,map_neg];abel

theorem run (e : Estimate u) (h : Begin u seed) (c : Counts u)
    (initial : Q₀.live seed 0 seed.start) :
    Nonempty (Q₀.Run seed) :=
  Round.Plan.build h.start initial (presentation e h c)

end HaefligerThurston.Fourier.Tower.Pass
