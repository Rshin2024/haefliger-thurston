import FourierRoundReentry
/-!
# Autonomous iteration conditional only on the finite preliminary correction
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

def Preliminary (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι)) :=
  ∀ m st, (m=0 → st=seed.start) → Q.live seed m st →
    (seed.view st).Ready m → Nonempty (Q.Presentation seed m st)

def Follows (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι)) (m : ℕ)
    (st st' : Bootstrap.Stage (Frame ι)) :=
  ∃ (ok : (seed.view st).Ready m) (v : Q.Presentation seed m st)
    (y : Q.Product ok v), y.stage = st'

theorem local_step (u : Q.live seed m st) (start : Q.Start seed)
    (hz : m=0 → st=seed.start) (ok : (seed.view st).Ready m)
    (v : Q.Presentation seed m st) :
    ∃ st', seed.Step m st st' ∧ Q.live seed (m+1) st' ∧ Q.Follows seed m st st' := by
  obtain ⟨y⟩ := perform u start hz ok v
  exact ⟨y.stage,y.step,Product.reenter u hz y,ok,v,y,rfl⟩

structure Run (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι)) where
  stage : ℕ → Bootstrap.Stage (Frame ι)
  start : stage 0 = seed.start
  live : ∀ i, Q.live seed i (stage i)
  follows : ∀ i, Q.Follows seed i (stage i) (stage (i+1))
  bounds : (seed.asTower stage start).LocalBounds

theorem build (start : Q.Start seed) (init : Q.live seed 0 seed.start)
    (prelim : Q.Preliminary seed) : Nonempty (Q.Run seed) := by
  obtain ⟨S,hS,h,b,_⟩ := seed.build (Q.live seed) (Q.Follows seed) init
    (fun i st hz u ok => (prelim i st hz u ok).elim (local_step u start hz ok))
  exact ⟨S,hS,fun i => (h i).1,fun i => (h i).2,b⟩

namespace Run
variable (u : Q.Run seed)

def tower := seed.asTower u.stage u.start

theorem ready (i : ℕ) : u.tower.Ready i := u.tower.all_ready u.bounds i

theorem selected (i : ℕ) :
    ∃ (v : Q.Presentation seed i (u.stage i))
      (y : Q.Product ((seed.sameAt u.stage u.start i).ready (u.ready i)) v),
      y.stage = u.stage (i+1) := by
  obtain ⟨_,v,y,e⟩ := u.follows i
  exact ⟨v,y,e⟩

end Run
end Plan

end HaefligerThurston.Fourier.Tower.Round
