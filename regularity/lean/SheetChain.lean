import SheetKernel

/-! Stability under the original differential and projection to
the distinguished color, including all actor terms. -/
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

variable {v : Cut.Col ι I (Bundle ι)}

lemma run_entries (X : Matrix (Diagram.shape (Graph.act ι)) q) {w : I →₀ Bundle ι}
    (h : w ∈ entries (fun _ => kernelAt l)) :
    (W ι).run X w ∈ entries (fun _ => kernelAt l) := by
  apply each_mem
  intro i _
  rw [Left.run_single]
  apply AddSubgroup.add_mem
  · apply entries_one
    exact sign_mem _ (member_d (h i))
  · intro j
    rw [Left.attach_apply]
    exact member_act (h i) _

theorem marked_vert (X : Matrix (Diagram.shape (Graph.act ι)) q)
    (e : v ∈ marked ι I) : vertical (W ι) X ι v ∈ marked ι I := by
  apply each_mem
  rintro ⟨l,i⟩ _
  rw [←Cut.line_one,vert_line]
  have a : single i (v (l,i)) ∈ entries (fun _ => kernelAt l) := entries_one (e (l,i))
  apply marked_line
  exact sign_mem _ (run_entries X a)

def applyAt {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : I → M →+ N) : (I →₀ M) →+ (I →₀ N) :=
  liftAddHom fun i => (singleAddHom i).comp (f i)

lemma applyAt_one {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : I → M →+ N) (i : I) (z : M) :
    applyAt f (single i z) = single i (f i z) := liftAddHom_apply_single _ _ _

lemma applyAt_get {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : I → M →+ N) (z : I →₀ M) (i : I) :
    applyAt f z i = f i (z i) := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add j a v _ _ ih =>
    rw [map_add,applyAt_one,Finsupp.add_apply,Finsupp.add_apply,ih,map_add]
    by_cases e : i=j
    · subst j;rw [single_eq_same,single_eq_same]
    · rw [single_eq_of_ne e,single_eq_of_ne e,map_zero]

def project (ι I : Type) [Fintype ι] := applyAt (fun _ : I => origin ι)

lemma project_attach (x : I →₀ Gauge.Tag ι) (y : Bundle ι) :
    project ι I ((W ι).attach x y) = (acting ι).attach x (origin ι y) := by
  apply Finsupp.ext
  intro i
  rw [project,applyAt_get,Left.attach_apply,Left.attach_apply]
  exact Diagram.each_act _ _ _

lemma project_vertical (X : Matrix (Diagram.shape (Graph.act ι)) q) (w : I →₀ Bundle ι) :
    project ι I ((W ι).run X w) = (acting ι).run X (project ι I w) := by
  apply each_eq ((project ι I).comp ((W ι).run X)) (((acting ι).run X).comp (project ι I))
  intro i _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Left.run_single,map_add,project_attach,
    project,applyAt_one,applyAt_one,Left.run_single,sign_natural]
  have u : origin ι ((W ι).d (w i)) = (acting ι).d (origin ι (w i)) :=
    Diagram.Morph.pass_face _ _
  rw [u]

end HaefligerThurston.Sheets
