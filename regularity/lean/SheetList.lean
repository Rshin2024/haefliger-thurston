import SheetReplace

/-! Degreewise replacement on signed lists. The same exterior bounds
are used for every member of each list. -/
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
variable {x : FreeAbelianGroup (Color.Source ι κ)}
    {u v : κ→Prop} {i : κ}


def restrictTo (ι : Type) [Fintype ι] (l : Λ → κ) :=
  (Diagram.retainColors (Graph.act ι) l).pass

lemma restrict_realize (l : Λ→κ) (F : Palette ι κ (Fin (n+1))) :
    restrictTo ι l (realize F) = realize (Color.restrict F l) := Color.retain .. 

def overwrite (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (u : κ→Prop) (i : κ) :
    FreeAbelianGroup (Color.Source ι κ) →+ Cycle ι κ :=
  FreeAbelianGroup.lift (fun z => realize (replace E d A u i z.2))

lemma overwrite_one (F : Palette ι κ (Fin (n+1))) :
    overwrite E d A u i (.of ⟨n,F⟩) = realize (replace E d A u i F) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma cost (w : Terms (member E d A n) r x) (u : κ→Prop) (i : κ) :
    Terms (Single E d A n) r (overwrite E d A u i x) := by
  apply w.change
  rintro _ ⟨F,h,_,rfl⟩
  exact ⟨_,good_replace h u i,overwrite_one _⟩

lemma commute (w : Terms (member E d A n) r x) (u : κ→Prop) (i : κ) (l : Λ→κ) (b : Λ) :
    restrictTo ι l (overwrite E d A u i x) =
      overwrite E d A (u ∘ l) b (FreeAbelianGroup.map (keep l) x) := by
  let f := (restrictTo ι l).comp (overwrite E d A u i)
  let g := (overwrite E d A (u ∘ l) b).comp (FreeAbelianGroup.map (keep l))
  apply sub_eq_zero.mp
  change (f-g) x = 0
  apply AddMonoidHom.mem_ker.mp
  apply w.mem
  rintro _ ⟨F,h,_,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [AddMonoidHom.sub_apply,sub_eq_zero]
  dsimp only [f,g]
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,overwrite_one,restrict_realize,
    restrict_replace h _ _ _ b,FreeAbelianGroup.map,FreeAbelianGroup.lift_apply_of]
  exact (overwrite_one (Color.restrict F l)).symm

lemma restrict_same (l : Λ→κ) (e : ∀ j, u (l j) ↔ v (l j)) :
    restrictTo ι l (overwrite E d A u i x) = restrictTo ι l (overwrite E d A v i x) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of s =>
    obtain ⟨n,f⟩ := s
    rw [overwrite_one,overwrite_one,restrict_realize,restrict_realize,changes i e]

lemma preserve_kernel (w : Terms (member E d A n) r x) (u : κ→Prop) (i : κ)
    (l : Λ→κ) [Nonempty Λ] (e : FreeAbelianGroup.map (keep l) x = 0) :
    restrictTo ι l (overwrite E d A u i x) = 0 := by
  rw [commute w _ _ _ (Classical.arbitrary Λ),e,map_zero]

end HaefligerThurston.Sheets
