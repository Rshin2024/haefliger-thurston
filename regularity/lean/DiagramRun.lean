import DiagramLiftLink
import DiagramTorus
import FourierTraceHistory

/-! Direct application to the actual stage transition produced
by the paired construction. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Fourier Fourier.Tower Fourier.Tower.Round
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m : ℕ}
    {t : Bootstrap.Parameters} {Q : Plan ι t} {seed : Bootstrap.Seed t (Frame ι)}
    {u v : Bootstrap.Stage (Frame ι)}


structure Transition (u v : Frame ι) (d : ℕ) where
  F : Arrow v.X u.X
  b : Wall.Tuples.Tensor.Col u.index (Actual ι)
  link : TupleLink F d v.chain u.chain b

lemma live_cycle (e : Q.live seed m u) : TupleCycle u.payload.X Q.d u.payload.chain :=
  ⟨e.terms.mem _ (fun _ h => Literal.deg h),
    e.terms.mem _ (fun _ h => Literal.low h),e.closed⟩

structure Step (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι)) (m : ℕ)
    (u v : Bootstrap.Stage (Frame ι)) where
  ok : (seed.view u).Ready m
  input : Q.Presentation seed m u
  output : Q.Product ok input
  eq : output.stage=v

lemma specific (e : Q.Follows seed m u v) : Nonempty (Step Q seed m u v) := by
  obtain ⟨ok,z,w,h⟩ := e
  exact ⟨ok,z,w,h⟩

def Step.link (e : Step Q seed m u v) : Transition u.payload v.payload Q.d := by
  obtain ⟨ok,z,w,rfl⟩ := e
  have h := w.finished.pair
  refine ⟨comparison (Q.rows ok),w.link,h.link.grade.1,h.link.grade.2,?_⟩
  change Wall.Tuples.Paired.classes ((comparison (Q.rows ok)).apply w.chain) -
    Wall.Tuples.Paired.classes u.payload.chain = Wall.Tuples.Paired.classes (u.payload.X.d w.link)
  rw [comparison_value]
  exact h.relation

abbrev result (R : Q.Run seed) (m : ℕ) := (R.stage m).payload

def step (R : Q.Run seed) (m : ℕ) : Step Q seed m (R.stage m) (R.stage (m+1)) :=
  ⟨(seed.sameAt R.stage R.start m).ready (R.ready m),R.presentation m,R.step m,R.step_eq m⟩

def next (R : Q.Run seed) (m : ℕ) :
    Transition (result R m) (result R (m+1)) Q.d :=
  (step R m).link

theorem lifted_run (R : Q.Run seed) (m : ℕ) :
    Lifted (Torus.style ι) (result R m).X Q.d (result R m).chain :=
  lift_cycle Torus.right (live_cycle (R.live m))

theorem lifted_successor (R : Q.Run seed) (m : ℕ) :
    Joined (Torus.style ι) (next R m).F Q.d (result R (m+1)).chain (result R m).chain
      (next R m).b :=
  lift_link Torus.right (live_cycle (R.live (m+1))) (live_cycle (R.live m)) (next R m).link

end HaefligerThurston.Diagram
