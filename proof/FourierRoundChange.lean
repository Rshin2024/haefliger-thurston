import FourierRoundKeep
/-!
# A closed row-level update at one adaptive step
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

open Center

def retain (F : Set I) (h : I→ℕ) (l : J→ℕ) (V : Scale.Tags J) (p D : ℕ) :=
  kept (Scale.joint (tags F) V) (ht h l) p D

structure Result {t : Bootstrap.Parameters} (T : Bootstrap.Tower t) (m : ℕ)
    (X : Matrix (shape (Actual ι)) h) (F : Set I)
    (Z : ℕ→Set (Lifts ι)) (g : Age.Grades h ν) (C p L : ℕ) : Prop where
  data : Data X F Z g C p L (Age.size T m true)
  high : ∀ f∈actors X F ∪ relative X F, ∀ r, t.r₀ ≤ r → torusGauge f r ≤ T.upper m r

variable [DecidableEq ι] {H : Radius} {w₀ : Schedule ι H n} {z : Mix.Profile}
    {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {ok : T.Ready m} {θ α : ℝ}
    {e : t.ε≤θ} {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}


abbrev level (n : ℕ) (ok : T.Ready m) (e : t.ε≤θ) (z : Mix.Profile) (D p : ℕ)
    (F : Set I) (h : I→ℕ) :=
  retain F h (formalResolution ι (Tower.radius T m) n).height
    (Mix.assigned (Age.active n ok e) z D p) p D

abbrev upgrade (X : Matrix (shape (Actual ι)) h) (n : ℕ) (ok : T.Ready m) (e : t.ε≤θ) :=
  change X (Mix.contraction (Age.active n ok e))

theorem advance (u : Data X F Z g C p L δ) (y : Mix.Output ok e (Mix.carry t) v₀)
    (ha : actors X F ⊆ U) (hs : δ ≤ scale T m * allowance T m θ)
    (hw : L≤P.w 0) (cost : 2^D≤C) :
    let H := (formalResolution ι (Tower.radius T m) n).height
    let W := (upgrade X n ok e).matrix
    let F' := level (ι:=ι) n ok e z D p F h
    let Z' := Age.updated Z ν (Age.motions v₀.guard.scale D)
    Result T m W F' Z' (g.raise H) C p (P.w D) := by
  let A := Mix.contraction (Age.active (ι:=ι) n ok e)
  let W := (upgrade X n ok e).matrix
  let R := v₀.guard.scale
  let G := level (ι:=ι) n ok e z D p F h
  let H := (formalResolution ι (Tower.radius T m) n).height
  let V := Mix.assigned (Age.active (ι:=ι) n ok e) z D p
  let Z' := Age.updated Z ν (Age.motions R D)
  have prior := u.rows ha hs v₀.guard hw
  have b : ∀ k q, ht h H q < p → (Scale.joint (tags F) V).ok k q → k+jump p ≤ D →
      R.After (tags F) V h H (k+jump p) (ht h H q-1) (W.row q) :=
    fun _ _ e a _ => (y.local_control.change_rows (Mix.room_price v₀) prior e a).2
  have c : ∀ q ∈ G, Terms Scope.piece (P.w D) (W.row q) ∧
      W.row q ∈ Age.PaidAt Z' (ν+1) C ((g.raise H).val q) (g.raise H).val ∧
      Age.Bounds T m true (W.row q) := by
    rintro q ⟨hq,k,a,d⟩
    have hd := budget (ht h H) q d
    have f := Age.changed_rows y prior (u.old D) cost a hq hd
    exact ⟨width (b k q hq a hd) hd,f.2.1,f.2.2.2⟩
  refine ⟨⟨fun _ a => a.1,closed b,fun i hi => (c _ hi).1,fun i hi => (c _ hi).2.1,
    fun i hi => (c _ hi).2.2.lifts,?_⟩,?_⟩
  · rintro _ ⟨i,h,f⟩
    exact (c i h).2.2.low _ f
  · rintro _ (⟨i,h,f⟩|⟨i,h,f⟩)
    · exact (c i h).2.2.actors _ f
    · exact (c i h).2.2.high _ f

end HaefligerThurston.Fourier.Tower.Round
