import FourierInitialPaths
/-!
# Data on the active part of a differential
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

def tags (F : Set I) : Scale.Tags I where
  ok _ i := i∈F
  mono _ a := a

def Closed (X : Matrix (shape (Actual ι)) h) (F : Set I) :=
  ∀ i∈F, ∀ t ∈ (pack (X.row i)).support, t.1 ∈ F

def actors (X : Matrix (shape (Actual ι)) h) (F : Set I) : Set (Lifts ι) :=
  {f | ∃ i∈F, f∈Age.entries (X.row i)}

def relative (X : Matrix (shape (Actual ι)) h) (F : Set I) : Set (Lifts ι) :=
  {f | ∃ i∈F, f∈Age.ratios (X.row i)}

structure Data (X : Matrix (shape (Actual ι)) h) (F : Set I)
    (Z : ℕ→Set (Lifts ι)) (g : Age.Grades h ν) (C p L : ℕ) (δ : ℝ) : Prop where
  low : ∀ i∈F, h i < p
  closed : Closed X F
  width : ∀ i∈F, Terms Scope.piece L (X.row i)
  paid : ∀ i∈F, X.row i ∈ Age.PaidAt Z ν C (g.val i) g.val
  projects : ∀ i∈F, ∀ t ∈ (pack (X.row i)).support,
    ∀ a∈t.2.val, (torus ι).ρ (Mix.pick a) = a
  fine : ∀ f∈relative X F, torusGauge f 1 ≤ δ

variable (u : Data X F Z g C p L δ)

lemma Data.narrow {T : Set I} (u : Data X F Z g C p L δ) (h : T ⊆ F) (a : Closed X T) :
    Data X T Z g C p L δ :=
  ⟨fun i e => u.low i (h e),a,fun i e => u.width i (h e),fun i e => u.paid i (h e),
    fun i e => u.projects i (h e),fun _ ⟨i,e,v⟩ => u.fine _ ⟨i,h e,v⟩⟩

lemma Data.mono {M : ℕ} {ε : ℝ} (u : Data X F Z g C p L δ) (h : L≤M) (e : δ≤ε) :
    Data X F Z g C p M ε :=
  ⟨u.low,u.closed,fun i hi => (u.width i hi).enlarge h,u.paid,u.projects,
    fun _ a => (u.fine _ a).trans e⟩

lemma Data.old (u : Data X F Z g C p L δ) (D : ℕ) :
    Age.Old X (tags F) Z g C p D :=
  fun _ i _ e _ => u.paid i e

universe v'
lemma Data.cover {E : Type v'} {t : Bootstrap.Parameters} {a : Bootstrap.Seed t E} {ε : ℝ}
    (u : Data X F Z g C p L δ) (e : Age.Prior a ν Z)
    (he : 0<ε) (hw : ε≤1/4) (hb : Budget (C*p) ε a.T₀) :
    ∀ f∈actors X F, Actor (fun q : Row Unit => Z q.2) () (C*p) f := by
  rintro f ⟨i,hi,hf⟩
  exact Age.covers _ (u.paid i hi) (fun _ => (g.le i _).trans (u.low _ hi).le)
    e he hw hb f hf

lemma Data.low_actor {i : I} (u : Data X F Z g C p L δ)
    (hi : i∈F) {t : Pin I (Actual ι)} (ht : t ∈ (pack (X.row i)).support)
    (ha : a ∈ t.2.val) (hb : b ∈ t.2.val) :
    Near δ (action (Mix.pick a)) (action (Mix.pick b)) :=
  Initial.ratio_near (u.fine _ ⟨i,hi,t,ht,a,ha,b,hb,rfl⟩)

end HaefligerThurston.Fourier.Tower.Round
