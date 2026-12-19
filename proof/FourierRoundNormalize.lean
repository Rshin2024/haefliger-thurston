import FourierRoundAdmission
import PairedCycle
/-!
# Normalizing each surviving coefficient in the coinvariant class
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

open Wall.Tuples.Paired
open scoped Classical

variable {G : Type} [Group G] {d : ℕ} {y : Col I G} {R : Scale G}
  {f o : Bool} {τ : I→Bool}


def normalizer (I G : Type) [Group G] : Col I G →+ Col I G :=
  onPins (fun t => atList t.1 (normal t.2.val))

lemma atom (t : Pin I G) :
    normalizer I G (atomOf t) = atList t.1 (normal t.2.val) := on_atom _ _

lemma class_normal (y : Col I G) : classes (normalizer I G y) = classes y := by
  apply pin_eq (f:=classes.comp (normalizer I G)) (g:=classes)
  intro t _
  rw [AddMonoidHom.comp_apply,atom,←shifted (last t.2.val),normal,move_last]
  rfl

lemma normal_d (X : Matrix (shape G) h) (y : Col I G) :
    classes (X.d (normalizer I G y)) = classes (X.d y) :=
  class_map (matrix_right X) (class_normal y)

lemma normal_cycle (X : Matrix (shape G) h) (c : classes (X.d y)=0) :
    classes (X.d (normalizer I G y))=0 := (normal_d X y).trans c

lemma normal_link {f : Col J G →+ Col I G} (a : Right f) (X : Matrix (shape G) h)
    {z : Col J G} {t : Col I G}
    (c : classes (f z)-classes y=classes (X.d t)) :
    classes (f (normalizer J G z))-classes y=classes (X.d (normalizer I G t)) := by
  rw [normal_d,class_map a (class_normal z),c]

lemma normalize_pair {q : List G} (h : ∀ a∈q, ∀ b∈q, R.near k f a b) :
    ∀ a∈normal q, ∀ b∈normal q, R.near (k+2) f a b := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have hl := last_mem q (List.ne_nil_of_mem hx)
  exact Scale.right (Scale.up (h x hx y hy)) (R.inv (R.self (h _ hl _ hl)))

def Literal (F : Set I) (h : I→ℕ) (d n : ℕ) (Q : G→G→Prop) (y : Col I G) :=
  ∃ i∈F, ∃ q : List G, h i < d ∧ h i + q.length = n+1 ∧
    1 < q.length ∧ last q = 1 ∧ (∀ a∈q, ∀ b∈q, Q a b) ∧ y=atList i q

def Plain (F : Set I) (h : I→ℕ) (d n : ℕ) (y : Col I G) :=
  Literal F h d n (fun _ _ => True) y

lemma normalize_terms (u : Terms (R.slot S h (fun _ => f) k o n) m y)
    (e : y ∈ low (Normal G) h d) (v : d≤n)
    (tag : ∀ i, h i < d → S.ok k i → i∈F) :
    Terms (Literal F h d n (R.near (k+2) f)) m (normalizer I G y) := by
  rw [←mul_one m]
  apply active_map Scale.pure_slot u
  intro t ht w
  obtain ⟨a,U,c,hg,b⟩ := w.read
  have y := Age.Rule.pin_drop e ht
  rw [atom]
  have l := normal_length t.2.val
  exact Terms.single ⟨_,tag _ y a,_,y,by omega,by omega,normal_last _,
    normalize_pair (fun _ x _ z => c.close _ (hg _ x) _ (hg _ z)),rfl⟩

end HaefligerThurston.Fourier.Tower.Round
