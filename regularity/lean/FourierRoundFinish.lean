import FourierRoundComparison
/-!
# Finite one-step differential, new normalized cycle and comparison link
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

open Wall.Tuples.Paired Center
open scoped Classical

variable {N : Net (Actual ι)} {B : Finset (Actual ι × Actual ι)}
  {d q M : ℕ} {A : Finset I}

structure Finished {t : Bootstrap.Parameters} (T : Bootstrap.Tower t) (m : ℕ)
    (E : Extension X l) (mark : Mark E.matrix) (F : Set I) (A' : Finset (I × J))
    (Z : ℕ → Set (Lifts ι)) (g : Age.Grades h ν) (C p d L M H : ℕ)
    (x : Col I (Actual ι)) (w : Col (I × J) (Actual ι)) (b : Col I (Actual ι)) : Prop where
  base : mark.at0∈A'
  count : A'.card * (1+L) ≤ H
  length : M ≤ H
  retained : Result T m E.matrix (↑A') Z (g.raise l) C p L
  compared : Compared T m E F (↑A') Z g C L
  pair : Pair T m E F (↑A') d M x w b


variable [DecidableEq ι] {H : Radius} {w₀ : Schedule ι H n} {z : Mix.Profile}
    {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {ok : T.Ready m} {θ α : ℝ}
    {e : t.ε≤θ} {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}

abbrev newMark (a : Mark X) (n : ℕ) (ok : T.Ready m) (e : t.ε≤θ) :=
  refinedMark a (Mix.contraction (Age.active n ok e))

theorem finish (y : Mix.Output ok e (Mix.carry t) v₀)
    (old : Data X F Z g C p L δ) (ha : actors X F ⊆ U)
    (hs : δ ≤ scale T m * allowance T m θ) (hw : L≤P.w 0) (cost : 2^D≤C)
    (a : Mark X) (at0 : a.at0∈F)
    (base : Net.Contains X F B) (adm : ∀ i≤d, Initial.Accepted v₀.guard.scale (Initial.descend N B i))
    (hd : d<p) (hD : depth p d≤D)
    (u : Terms (N.couple F h d) M x) (cycle : classes (X.d x)=0) :
    let E := upgrade X n ok e
    let Z' := Age.updated Z ν (Age.motions v₀.guard.scale D)
    ∃ A' w b, Finished T m E (newMark a n ok e) F A' Z' g C p d
      (P.w D) (M*P.w (Net.charge p d)) (globalWidth p M (P.w D)) x w b := by
  have prior := old.rows ha hs v₀.guard hw
  obtain ⟨w,b,hb⟩ := paired y prior base adm hd hD u cycle
  have res := advance old y ha hs hw cost
  let j := (newMark a n ok e).at0
  have hj : ↑({j} : Finset _) ⊆ level (ι:=ι) n ok e z D p F h := by
    intro i h
    rw [Finset.mem_singleton.mp h]
    exact root_active y a at0 hd hD
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hb.finite res hj
  have hv : Net.charge p d ≤ D := by unfold depth at hD;omega
  have hm := Nat.mul_le_mul_left M (P.mono hv)
  have he := closure_le p hm (by rw [Finset.card_singleton] : ({j}:Finset _).card≤1)
  exact ⟨_,w,b,h₀ (Finset.mem_singleton_self _),
    (Nat.mul_le_mul_right (1+P.w D) h₂).trans he,hm.trans (chain_le p M _),h₃,
    compared y prior (old.old D) cost h₁,h₄⟩

end HaefligerThurston.Fourier.Tower.Round
