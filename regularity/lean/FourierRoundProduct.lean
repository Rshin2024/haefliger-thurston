import FourierRoundPresentation
/-!
# Constructing all output data from the paired presentation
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

abbrev basis (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι))
    (m : ℕ) (st : Bootstrap.Stage (Frame ι)) :=
  formalResolution ι (Tower.radius (seed.view st) m) Q.n

abbrev index (Q : Plan ι t) (seed : Bootstrap.Seed t (Frame ι))
    (m : ℕ) (st : Bootstrap.Stage (Frame ι)) := st.payload.index × (Q.basis seed m st).index

abbrev rows (Q : Plan ι t) (ok : (seed.view st).Ready m) :=
  upgrade st.payload.X Q.n ok Q.budget.radius

def Presentation.localWidth (_v : Q.Presentation seed m st) :=
  (Q.price seed m st).w Q.D

def Presentation.total (v : Q.Presentation seed m st) :=
  globalWidth Q.p (v.a+v.b) v.localWidth

def Presentation.length (v : Q.Presentation seed m st) :=
  (v.a+v.b)*(Q.price seed m st).w (Net.charge Q.p Q.d)

structure Product (Q : Plan ι t) (ok : (seed.view st).Ready m) (v : Q.Presentation seed m st) where
  permit : Q.allowed ok v.letters
  output : Mix.Output ok Q.budget.radius (Mix.carry t) permit
  kept : Finset (Q.index seed m st)
  chain : Col (Q.index seed m st) (Actual ι)
  link : Col st.payload.index (Actual ι)
  finished : Finished (seed.view st) m (Q.rows ok)
    (newMark st.payload.mark Q.n ok Q.budget.radius) (↑st.payload.kept) kept
    (Age.updated st.payload.history st.payload.age (Age.motions permit.guard.scale Q.D))
    st.payload.grades (2^Q.D) Q.p Q.d v.localWidth v.length v.total st.payload.chain chain link

lemma perform (u : Q.live seed m st) (start : Q.Start seed)
    (hz : m=0 → st=seed.start) (ok : (seed.view st).Ready m)
    (v : Q.Presentation seed m st) : Nonempty (Q.Product ok v) := by
  obtain ⟨y,out⟩ := live.enter Q u start hz ok v.bounds
  obtain ⟨base,adm⟩ := live.accepted u start hz ok v y
  have h := coarse_ready (ι:=ι) (n:=Q.n) ok Q.budget.radius (one_le_two.trans Q.order)
  obtain ⟨A,w,b,a⟩ := finish out u.data (fun _ h => Or.inl (Or.inl h))
    h (Q.price_le _ _ _) le_rfl st.payload.mark u.root base adm Q.below Q.levels
    v.coupled (v.closed u)
  have hl : Net.charge Q.p Q.d ≤ Q.D :=
    (Nat.le_add_right _ _).trans ((depth_low _ _).trans Q.levels)
  exact ⟨y,out,A,w,b+v.boundary,a.correct v.exact v.correction ((Q.price _ _ _).mono hl)⟩

def Product.next (y : Q.Product ok v) : Frame ι where
  index := Q.index seed m st
  h := ht st.payload.h (Q.basis seed m st).height
  X := (Q.rows ok).matrix
  mark := newMark st.payload.mark Q.n ok Q.budget.radius
  kept := y.kept
  axes := Scope.labels st.payload.axes (Tower.radius (seed.view st) m) Q.n
  age := st.payload.age+1
  grades := st.payload.grades.raise (Q.basis seed m st).height
  history := Age.updated st.payload.history st.payload.age (Age.motions y.permit.guard.scale Q.D)
  chain := y.chain
  localWidth := v.localWidth
  width := v.total

end Plan

end HaefligerThurston.Fourier.Tower.Round
