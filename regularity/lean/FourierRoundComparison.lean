import FourierRoundPaired
/-!
# The comparison rows use only retained old labels and the same price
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

structure Compared {t : Bootstrap.Parameters} (T : Bootstrap.Tower t) (m : ℕ) (E : Extension X l)
    (F : Set I) (F' : Set (I × J)) (Z : ℕ → Set (Lifts ι))
    (g : Age.Grades h ν) (C L : ℕ) : Prop where
  paid : ∀ q∈F', E.compare (node (Actual ι) q) ∈ Age.PaidAt Z (ν+1) C
    ((g.raise l).val q) g.val
  measured : ∀ q∈F', Age.Bounds T m false (E.compare (node (Actual ι) q))
  width : ∀ q∈F', Terms Scope.piece L (E.compare (node (Actual ι) q))
  labels : ∀ q∈F', ∀ t∈(pack (E.compare (node (Actual ι) q))).support, t.1∈F

variable [DecidableEq ι] {H : Radius} {w₀ : Schedule ι H n} {z : Mix.Profile}
    {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {ok : T.Ready m} {θ α : ℝ}
    {e : t.ε≤θ} {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}


lemma compared (y : Mix.Output ok e (Mix.carry t) v₀)
    (prior : v₀.guard.scale.Rows (tags F) h (fun _ => false) X.row p 0)
    (ages : Age.Old X (tags F) Z g C p D) (cost : 2^D ≤ C) {A' : Finset
      (I × (formalResolution ι (Tower.radius T m) n).index)}
    (ha : ↑A' ⊆ level (ι:=ι) n ok e z D p F h) :
    Compared T m (upgrade X n ok e) F (↑A') (Age.updated Z ν (Age.motions v₀.guard.scale D))
      g C (P.w D) := by
  let E := upgrade X n ok e
  let H := (formalResolution ι (Tower.radius T m) n).height
  let Z' := Age.updated Z ν (Age.motions v₀.guard.scale D)
  have hb : ∀ q∈A',
      E.compare (node (Actual ι) q) ∈ Age.PaidAt Z' (ν+1) C ((g.raise H).val q) g.val ∧
      Age.Bounds T m false (E.compare (node (Actual ι) q)) ∧
      Terms Scope.piece (P.w D) (E.compare (node (Actual ι) q)) ∧
      ∀ t∈(pack (E.compare (node (Actual ι) q))).support, t.1∈F := by
    intro q hq
    obtain ⟨v,i,b,d⟩ := ha hq
    have e₀ := budget (ht h H) q d
    have u := Age.changed_rows y prior ages cost b v e₀
    have w := (y.local_control.change_rows (Mix.room_price v₀) prior v b).1
    exact ⟨u.1,u.2.2.1,width w e₀,
      fun _ h => (term_at Scale.pure_slot w h).read.1⟩
  exact ⟨fun q h => (hb q h).1,fun q h => (hb q h).2.1,fun q h => (hb q h).2.2.1,
    fun q h => (hb q h).2.2.2⟩

end HaefligerThurston.Fourier.Tower.Round
