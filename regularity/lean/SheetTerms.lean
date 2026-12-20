import SheetChain

/-! A normalized signed expression with a lower bound on sheet
length, a common derivative order and a stage upper bound. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Paths Wall Finsupp
variable {I : Type} {q : I → ℕ}
    {X₀ : Matrix (Diagram.shape (Graph.act ι)) q}
    {R : DiagramFilling (acting ι) p}

variable {C : Localize.Control D R} {v : Cut.Col ι R.Index (Bundle ι)}
    {s a b u w : ℕ}


def allowed (C : Localize.Control D R) (s k a : ℕ) (i : Cut.All ι R.Index)
    (m : ℕ) (z : Bundle ι) :=
  (C.label i.2).active ∧ R.stage i.2 ≤ a ∧ s ≤ i.1.length ∧
    Eligible D k (R.stage i.2) (C.label i.2).walls m z

def term (C : Localize.Control D R) (s k a n : ℕ) :=
  Cut.entry (Cut.degree R.h) (allowed C s k a) n

lemma degree (h : Terms (term C s k a n) b v) :
    v ∈ (W ι).totalGrade (Cut.degree R.h) n := by
  apply Cut.entry_degree _ _ h
  rintro i m z ⟨_,_,_,F,hF,rfl⟩
  exact Diagram.Grid.trace_grade _ List.length_ofFn

lemma at_index (h : Terms (term C s k a n) b v) (p : Cut.All ι R.Index) :
    Terms (Eligible D k (R.stage p.2) (C.label p.2).walls (n-Cut.degree R.h p)) b (v p) := by
  rw [←mul_one b]
  apply h.map (Finsupp.applyAddHom p)
  rintro _ ⟨q,m,z,e,g,rfl⟩
  change Terms _ 1 (single q z p)
  by_cases a : p=q
  · subst q
    rw [single_eq_same,show n-Cut.degree R.h p = m by omega]
    exact .single g.2.2.2
  rw [single_eq_of_ne a]
  exact .empty

lemma widen {s' k' a' : ℕ} (h : Terms (term C s k a n) b v) (p₁ : s'≤s) (p₂ : k≤k') (p₃ : a≤a') :
    Terms (term C s' k' a' n) b v := by
  apply h.relax
  rintro _ ⟨i,m,z,e,⟨f,c,l,t⟩,rfl⟩
  exact ⟨i,m,z,e,⟨f,c.trans p₃,p₁.trans l,Saved.less t Set.Subset.rfl p₂
    (Nat.add_le_add_left p₂ _)⟩,rfl⟩

lemma ends (h : Terms (term C s k a n) b v) (e : n<s) : v=0 := by
  apply AddSubgroup.mem_bot.mp
  apply h.mem
  rintro _ ⟨⟨l,i⟩,m,z,j,⟨_,_,r,_⟩,_⟩
  dsimp only [Cut.degree] at j r
  omega

end HaefligerThurston.Sheets
