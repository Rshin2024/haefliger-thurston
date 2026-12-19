import FourierAgeBudget
/-!
# Canonical short representatives of the charged actors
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
universe v'
variable {E : Type v'} {t : Bootstrap.Parameters} {seed : Bootstrap.Seed t E}
    {δ : ℝ} {u v : ℕ → ℕ}

def Prior (seed : Bootstrap.Seed t E) (ν : ℕ) (Z : ℕ→Set (Lifts ι)) :=
  ∀ j, ∀ g∈Z j, j<ν ∧ torusGauge g 1 ≤ exp (-time seed j/3)

lemma Prior.update (h : Prior seed ν Z)
    (e : ∀ g∈U, torusGauge g 1 ≤ exp (-time seed ν/3)) :
    Prior seed (ν+1) (updated Z ν U) := by
  intro j g hg
  rw [updated] at hg
  split at hg
  · rename_i hj;subst j;exact ⟨Nat.lt_succ_self _,e _ hg⟩
  · exact ⟨Nat.lt_succ_of_lt (h j g hg).1,(h j g hg).2⟩

lemma Paid.actor (q : Paid Z ν C u v a) (e : ∀ i, u i ≤ p) (h : Prior seed ν Z)
    (hd : 0<δ) (he : δ≤1/4) (b : Tower.Budget (C*p) δ seed.T₀) :
    Actor (fun x : Row Unit => Z x.2) () (C*p) (Mix.pick a) ∧
      (torus ι).ρ (Mix.pick a) = a ∧ torusGauge (Mix.pick a) 1 ≤ δ := by
  obtain ⟨g,hy,eg⟩ := q.actual e
  have hh : torusGauge g 1 ≤ δ := by
    obtain ⟨l,hl,rfl⟩ := hy
    have hz := hl.budget (seedClock seed) (r:=1) (d:=1/3) (by norm_num) zero_le_one
      (fun j x hx => by
        rw [one_mul]
        change _ ≤ exp (-(1/3)*time seed j)
        exact (h j x hx).2.trans_eq (by ring_nf))
    have hm := (first_product _).trans (exp_le_exp.mpr (hz.trans b))
    rw [exp_log (by positivity)] at hm
    linarith
  have hs : SmallLift g := fun x => ((Tame.size g 1 x).value).trans (hh.trans he)
  rw [Mix.pick,(torus ι).selected_eq hs eg]
  exact ⟨hy,eg,hh⟩

def entries (x : Col I (Actual ι)) :=
  {g | ∃ t ∈ (pack x).support, ∃ a ∈ t.2.val, Mix.pick a=g}

lemma covers (x : Col I (Actual ι)) {w : I→ℕ→ℕ}
    (q : x ∈ PaidAt Z ν C u w) (e : ∀ i, u i ≤ p) (h : Prior seed ν Z)
    (hd : 0<δ) (he : δ≤1/4) (b : Tower.Budget (C*p) δ seed.T₀) :
    ∀ g∈entries x, Actor (fun x : Row Unit => Z x.2) () (C*p) g := by
  rintro _ ⟨t,ht,a,ha,rfl⟩
  exact ((full_mem q ht a ha).actor e h hd he b).1

variable [DecidableEq ι] {z : Mix.Profile} {P : Wall.Price} {θ α : ℝ}
  {T : Bootstrap.Tower t} {ok : T.Ready m} {e : t.ε≤θ}
  {v : Mix.Permit (schedule n ok e ∅) U z P D p}

lemma active_motions (u : Mix.Output ok e α v) :
    ∀ g ∈ motions v.guard.scale D, torusGauge g 1 ≤ exp (-T.T m/3) ∧
      ∀ r, t.r₀≤r → torusGauge g r ≤ T.upper m r := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨u.coarse_vertex le_rfl ha,fun r h => (u.high le_rfl ha _ h).2⟩

end HaefligerThurston.Fourier.Tower.Age
