import FourierRoundNormalize
/-!
# Reading positive, normalized lists with their actual labels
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


variable {Q : G→G→Prop} {t : Pin I G}

lemma Literal.plain (u : Literal F h d n Q y) : Plain F h d n y := by
  obtain ⟨i,hi,q,b,e,x,z,_,rfl⟩ := u
  exact ⟨_,hi,_,b,e,x,z,fun _ _ _ _ => trivial,rfl⟩

lemma literal_pure (F : Set I) (h : I→ℕ) (d n : ℕ) (Q : G→G→Prop) :
    pure (Literal F h d n Q) :=
  fun _ ⟨i,_,l,_,_,_,_,_,e⟩ => ⟨i,l,e⟩

lemma Literal.read (u : Literal F h d n Q (atomOf t)) :
    t.1∈F ∧ h t.1<d ∧ h t.1 + t.2.val.length=n+1 ∧
    1 < t.2.val.length ∧ last t.2.val=1 ∧
    ∀ a∈t.2.val, ∀ b∈t.2.val, Q a b := by
  obtain ⟨i,hi,l,b,e,w,z,v,h₀⟩ := u
  obtain ⟨g,f⟩ := recognized h₀
  rw [g,f];exact ⟨hi,b,e,w,z,v⟩

lemma Literal.center (u : Literal F h d n Q (atomOf t)) {a : G} (e : a∈t.2.val) : Q a 1 := by
  have v := u.read
  have x := last_mem _ t.2.property.1
  rw [v.2.2.2.2.1] at x
  exact v.2.2.2.2.2 a e 1 x

lemma Literal.edge (u : Literal F h d n Q (atomOf t)) {a b : G}
    (e : a∈t.2.val) (f : b∈t.2.val) : Q a b :=
  u.read.2.2.2.2.2 _ e _ f

lemma Literal.deg (u : Literal F h d n Q y) : y ∈ graded (shape G) h n := by
  obtain ⟨i,_,l,_,e,_,_,_,rfl⟩ := u
  exact list_degree _ e

lemma Literal.low (u : Literal F h d n Q y) : y ∈ low (Normal G) h d := by
  obtain ⟨i,_,l,e,_,_,_,_,rfl⟩ := u
  exact leaf_low e _

def support (y : Col I G) := (pack y).support.image Prod.fst

lemma literal_tags (u : Terms (Literal F h d n Q) m y) :
    ↑(support y) ⊆ F ∧ (support y).card ≤ m := by
  refine ⟨?_,Finset.card_image_le.trans (support_width u (literal_pure _ _ _ _ _))⟩
  intro i hi
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  exact (term_at (literal_pure _ _ _ _ _) u ht).read.1

lemma restrict_terms (u : Terms (Literal F h d n Q) m y) {A : Set I}
    (e : ↑(support y) ⊆ A) : Terms (Literal A h d n Q) m y := by
  have hv : Terms (Literal A h d n Q) (m*1) y := by
    apply active_map (literal_pure _ _ _ _ _) u (AddMonoidHom.id _)
    intro t ht w
    obtain ⟨_,b,c,g,q,v⟩ := w.read
    exact Terms.single ⟨t.1,e (Finset.mem_image.mpr ⟨t,ht,rfl⟩),t.2.val,b,c,g,q,v,rfl⟩
  rwa [mul_one] at hv

end HaefligerThurston.Fourier.Tower.Round
