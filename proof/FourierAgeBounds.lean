import FourierAgeActors
/-!
# Per-occurrence old and new estimates including all surviving ratios
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {R : Scale (Actual ι)} {S : Tags I} {V : Tags J}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)}


open Real
variable {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {f o : Bool}
    {x : Col I (Actual ι)}

def ratios (x : Col I (Actual ι)) :=
  {g | ∃ t ∈ (pack x).support, ∃ a∈t.2.val, ∃ b∈t.2.val, Mix.quotient a b=g}

def size (T : Bootstrap.Tower t) (m : ℕ) (f : Bool) :=
  if f then exp (-(t.N-1)*T.T m) else exp (-T.T m/3)

structure Bounds (T : Bootstrap.Tower t) (m : ℕ) (f : Bool)
    (x : Col I (Actual ι)) : Prop where
  lifts : ∀ q∈(pack x).support, ∀ a∈q.2.val, (torus ι).ρ (Mix.pick a)=a
  actors : ∀ g∈entries x, ∀ r, t.r₀≤r → torusGauge g r ≤ T.upper m r
  low : ∀ g∈ratios x, torusGauge g 1 ≤ size T m f
  high : ∀ g∈ratios x, ∀ r, t.r₀≤r → torusGauge g r ≤ T.upper m r

lemma edges (hh : R.batch S h (fun _ => f) k o n x) {q : Pin I (Actual ι)}
    (e : q ∈ (pack x).support) (ha : a∈q.2.val) (hb : b∈q.2.val) :
    R.near k f a b := by
  obtain ⟨_,_,hg,hu,_⟩ := (term_at pure_slot hh e).read
  exact hg.close _ (hu _ ha) _ (hu _ hb)

variable [DecidableEq ι] {z : Mix.Profile} {P : Wall.Price} {θ : ℝ}
  {ok : T.Ready m} {e : t.ε≤θ}
  {v : Mix.Permit (schedule n ok e ∅) U z P D p}

theorem batch (u : Mix.Output ok e (Mix.carry t) v)
    (hh : v.guard.scale.batch S h (fun _ => f) k o r x)
    (d : k≤D) : Bounds T m f x := by
  constructor
  · intro q h a ha
    exact (u.signed d (edges hh h ha ha)).1
  · rintro _ ⟨q,h,a,ha,rfl⟩ r hr
    exact (u.high d (edges hh h ha ha) r hr).2
  · rintro _ ⟨q,h,a,ha,b,hb,rfl⟩
    cases f
    · exact u.coarse_edge d (edges hh h ha hb)
    · exact u.fine_edge d (edges hh h ha hb)
  · rintro _ ⟨q,h,a,ha,b,hb,rfl⟩ r hr
    exact (u.high d (edges hh h ha hb) r hr).1

omit [DecidableEq ι] in
theorem new_motions (d : k≤D)
    (hh : R.batch S h (fun _ => f) k true r x) :
    entries x ⊆ motions R D := by
  rintro _ ⟨q,h,a,ha,rfl⟩
  obtain ⟨_,_,hg,hu,_⟩ := (term_at pure_slot hh h).read
  exact ⟨a,R.mono d (hg.localize rfl _ (hu _ ha)),rfl⟩

end HaefligerThurston.Fourier.Tower.Age
