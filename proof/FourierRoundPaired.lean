import FourierRoundRecurrence
import PairedLiftCost
import BridgeAugmented
/-!
# The measured step with a paired presentation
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


def depth (p d : ℕ) := Net.charge p d + p*jump p + 2

lemma depth_low (p d : ℕ) : Net.charge p d + p*jump p ≤ depth p d := Nat.le_add_right _ _

lemma permitted {R : Scale (Actual ι)}
    (a : ∀ i≤d, Initial.Accepted R (Initial.descend N B i)) (F : Set I) :
    Net.accepted R (tags F) F N B d := by
  intro i hi
  rw [←Initial.descend_eq]
  exact permission (a i hi) _

variable [DecidableEq ι] {H : Radius} {w₀ : Schedule ι H n} {z : Mix.Profile}
    {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {ok : T.Ready m} {θ α : ℝ}
    {e : t.ε≤θ} {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}


theorem paired (y : Mix.Output ok e (Mix.carry t) v₀)
    (prior : v₀.guard.scale.Rows (tags F) h (fun _ => false) X.row p 0)
    (base : Net.Contains X F B) (a : ∀ i≤d, Initial.Accepted v₀.guard.scale (Initial.descend N B i))
    (hd : d<p) (hD : depth p d≤D)
    (u : Terms (N.couple F h d) M x) (cycle : classes (X.d x)=0) :
    let E := upgrade X n ok e
    let F' := level (ι:=ι) n ok e z D p F h
    ∃ w b, Pair T m E F F' d (M*P.w (Net.charge p d)) x w b := by
  let L := Mix.contraction (Age.active (ι:=ι) n ok e)
  obtain ⟨_,hw,_,hb,c,r⟩ := Net.lift_cycle X L B N base u cycle
  obtain ⟨w,b⟩ := Net.lifted_rate prior (Mix.room_price v₀) y.local_control (fine_paths v₀)
    base hd (permitted a _) u
  have e₁ : Net.charge p d + p*jump p≤D := (depth_low p d).trans hD
  have e₂ : Net.charge p d+2≤D := by unfold depth at hD;omega
  exact ⟨_,_,normalize_step y (E:=upgrade X n ok e) c r w b hw hb hd.le e₁ e₂⟩

lemma root_active (y : Mix.Output ok e (Mix.carry t) v₀)
    (a : Mark X) (ha : a.at0∈F) (hd : d<p) (hD : depth p d≤D) :
    (refinedMark a (Mix.contraction (Age.active n ok e))).at0 ∈
      level (ι:=ι) n ok e z D p F h := by
  have h₀ := y.local_control.root 0
  have h₁ := (refinedMark a (Mix.contraction (Age.active n ok e))).low0
  apply kept_of (k:=0)
  · exact h₁.le.trans_lt (by omega)
  · exact ⟨ha,h₀⟩
  · unfold depth at hD;omega

end HaefligerThurston.Fourier.Tower.Round
