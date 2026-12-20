import FourierRoundProduct
/-!
# Reentry at the next member of the adaptive sequence
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open Real Wall.Tuples.Paired Center
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {t : Bootstrap.Parameters}
  {seed : Bootstrap.Seed t (Frame ι)} {st : Bootstrap.Stage (Frame ι)}

namespace Plan
variable {Q : Plan ι t}

variable {ok : (seed.view st).Ready m} {v : Q.Presentation seed m st}

namespace Product

def stage (y : Q.Product ok v) : Bootstrap.Stage (Frame ι) where
  payload := y.next
  M := (seed.view st).upper m
  w := widthStep (seed.view st) m
  nn r := by
    have hn := (seed.view st).Mnn m r
    have hc := (seed.view st).cnn r
    unfold Bootstrap.Tower.upper
    positivity
  wnn := add_nonneg (mul_nonneg t.dnn ((seed.view st).wnn _))
    (mul_nonneg t.Ann (add_nonneg zero_le_one ((seed.view st).h_nn _)))

lemma step (y : Q.Product ok v) : seed.Step m st y.stage :=
  ⟨fun _ _ => le_rfl,le_rfl⟩

lemma widths (u : Q.live seed m st) (hz : m=0 → st=seed.start) (y : Q.Product ok v) :
    y.next.footprint Q.W Q.W₀ ≤ y.stage.w ∧ y.next.localWidth ≤ y.next.width := by
  have a := recurrence (seed.view st) m (u.fits hz) Q.budget.width Q.globalPos Q.positive
    v.count Q.growth Q.reserve
  exact ⟨max_le a.1 a.2.1,a.2.2⟩

lemma next_prior (u : Q.live seed m st) (y : Q.Product ok v) :
    Age.Prior seed y.next.age y.next.history := by
  apply u.past.update
  intro g hg
  rw [u.age]
  exact (Age.active_motions y.output _ hg).1

lemma next_small (y : Q.Product ok v) :
    ∀ f∈y.next.small, torusGauge f 1 ≤ exp (-Q.α*time seed (m+1)) := by
  have h := carry (seed.view st) m (Q.budget.carry.trans_eq Q.budget.precision.symm)
  intro f hf
  rcases hf with g|(g|g)
  · exact (y.finished.retained.data.fine f g).trans h
  · exact (y.finished.pair.new.low f g).trans h
  · exact (y.finished.pair.new.bounds.low f g).trans h

lemma next_high (y : Q.Product ok v) : y.next.initial y.stage.M t.r₀ := by
  intro f hf
  rcases hf with g|g|g
  · exact y.finished.retained.high _ (Or.inl g)
  · exact y.finished.retained.high _ (Or.inr g)
  · exact y.finished.pair.new.high _ g

theorem reenter (u : Q.live seed m st) (hz : m=0 → st=seed.start)
    (y : Q.Product ok v) : Q.live seed (m+1) y.stage := by
  have e := y.finished
  have w := widths u hz y
  have h := carry (seed.view st) m (Q.budget.carry.trans_eq Q.budget.precision.symm)
  refine ⟨congrArg Nat.succ u.age,e.base,Scope.rank _ _ _ u.rank,
    Scope.symmetric (Q.budget.setup ok) u.symmetry,next_prior u y,
    e.retained.data.mono le_rfl h,?_,w.2,w.1,e.pair.new.shape.enlarge e.length,
    e.pair.cycle,y.next_small,y.next_high,e.pair.new.bounds.lifts⟩
  exact (Nat.le_mul_of_pos_right _ (show 0<1+v.localWidth by omega)).trans e.count

end Product
end Plan

end HaefligerThurston.Fourier.Tower.Round
