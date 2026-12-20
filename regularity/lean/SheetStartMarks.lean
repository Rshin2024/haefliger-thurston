import SheetStart

/-! At the first correction, the error projects to zero throughout
the observed time range. Both complete columns have the compact mark. -/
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

variable {f₀ : ℕ → ℕ}

open Tower

lemma origin_defect (h : C.Pass k b f₀) (n : ℕ) (i : Cut.All ι R.Index)
    (e : Cut.level R.stage i < n) :
    origin ι ((defect (W ι) R.X ι (stage C k) (target R) n) i) = 0 := by
  obtain ⟨l,i⟩ := i
  by_cases u : l=[]
  · subst l
    have a : project ι R.Index ((W ι).run R.X (stage C k (n+1)) - target R) i = 0 := by
      rw [map_sub,project_vertical,start_project h,target_projects,Finsupp.sub_apply,sub_eq_zero]
      exact R.fill.edge _ i (Nat.lt_succ_of_lt e)
    rw [defect,Cut.line_get]
    rwa [project,applyAt_get] at a
  rw [defect,Cut.line_diff u,map_zero]

lemma target_marked (h : Terms (Light.occupant D) b R.value) (e : 0<p) :
    destination R ∈ marked ι R.Index := by
  rw [destination,target,Cut.line_one]
  apply entries_one
  exact ⟨(first_mark h e).2,by simp⟩

lemma start_marked (h : C.Pass k b f₀) (n : ℕ) :
    initial ι (stage C k) n ∈ marked ι R.Index := by
  apply (h.terms (n+1)).mem ((marked ι R.Index).comap
    ((Cut.line []).comp (liftAt C k)))
  rintro _ ⟨i,m,z,_,⟨_,_,u⟩,rfl⟩
  rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,liftAt,applyAt_one,Cut.line_one]
  apply entries_one
  exact ⟨lift_zero u (Nat.le_succ _),by simp⟩

lemma error_marked (h : C.Pass k b f₀) (a : Terms (Light.occupant D) b R.value)
    (e : 0<p) (n : ℕ) :
    defect (W ι) R.X ι (stage C k) (target R) n ∈ marked ι R.Index := by
  have w := marked_vert R.X (start_marked h n)
  rw [initial,vert_line,List.length_nil,Refinement.sign_zero] at w
  rw [defect,map_sub]
  exact AddSubgroup.sub_mem _ w (target_marked a e)

end HaefligerThurston.Sheets
