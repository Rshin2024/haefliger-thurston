import SheetTerms

/-! The degree-raising horizontal insertion on whole colored columns. -/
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


def transfer (C : Localize.Control D R) (k : ℕ) : Slice ι R.Index (Bundle ι) :=
  fun i => split D (k+1) (R.stage i) (C.label i).walls

def coneCost (ι : Type) [Fintype ι] (p : ℕ) := Fintype.card ι * expense ι p

lemma raise (h : Terms (term C s k a n) b v) (e : k<t) (q : n≤p+2) :
    Terms (term C (s+1) (k+1) a (n+1)) (b * coneCost ι p) ((transfer C k).cone v) := by
  apply h.map
  rintro _ ⟨⟨l,i⟩,m,z,d,⟨hi,g,c,f⟩,rfl⟩
  change l.length + R.h i + m = n at d
  rw [Slice.cone_one,coneCost]
  apply Cut.accumulate
  intro x _
  have r := price (r:=1) (Terms.single f) e (by omega : m≤p+2) x
  rw [one_mul] at r
  apply r.change (singleAddHom (x::l,i))
  intro y u
  refine ⟨(x::l,i),m,y,?_,⟨hi,g,Nat.succ_le_succ c,u⟩,rfl⟩
  dsimp only [Cut.degree,List.length_cons]
  omega

variable [Nonempty ι]

lemma keeps (h : Terms (term C s k a n) b v) (e : k<t) (q : n≤p+2)
    (u : v ∈ marked ι R.Index) :
    (transfer C k).cone v ∈ marked ι R.Index := by
  apply each_mem
  rintro ⟨l,i⟩ _
  rw [Slice.cone_one]
  apply sum_mem
  intro x _
  apply entries_one
  exact closed (at_index h (l,i)) e ((Nat.sub_le _ _).trans q) (u (l,i)) x

omit [Nonempty ι] in
lemma correction (h : Terms (term C s k a n) b v)
    (g : ∀ i, Cut.level R.stage i < r → origin ι (v i)=0) :
    (transfer C k).Splits R.stage r v := by
  intro i _ hi
  exact splits _ _ _ _ (tight (at_index h i)) (g i hi)

omit [Nonempty ι] in
lemma no_origin (h : Terms (term C (s+1) k a n) b v) (u : v ∈ marked ι R.Index)
    (i : Cut.All ι R.Index) : origin ι (v i) = 0 := by
  by_cases e : i∈v.support
  · have a := Cut.supported_entry (R:=fun p => s+1≤p.1.length)
      (fun _ _ _ t => t.2.2.1) h
    have d := Cut.over_iff.mp a i e
    exact kernel (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (Nat.succ_pos _) d)) (u i)
  rw [notMem_support_iff.mp e,map_zero]

end HaefligerThurston.Sheets
