import SheetVertical

/-! The prescribed boundary and the first lifted level. Neither
constructor depends on the truncation chosen later. -/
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

def target (R : DiagramFilling (acting ι) p) := single R.root (focus ι R.value)

def destination (R : DiagramFilling (acting ι) p) := Cut.line ([]:List ι) (target R)

lemma target_closed (R : DiagramFilling (acting ι) p) :
    (W ι).run R.X (target R) = 0 := by
  have u : (W ι).d (focus ι R.value) = 0 := by
    have e : Diagram.face _ R.value = 0 := R.cycle
    rw [show (W ι).d = Diagram.face _ from rfl,focus,←Diagram.Morph.pass_face,e,map_zero]
  rw [target,Left.run_single,u,map_zero,single_zero,Left.row_zero R.X _ R.bottom,
    map_zero,AddMonoidHom.zero_apply,add_zero]

lemma target_projects (R : DiagramFilling (acting ι) p) :
    project ι R.Index (target R) = R.source := by
  rw [target,project,applyAt_one,focus_origin]

def liftAt (C : Localize.Control D R) (k : ℕ) :=
  applyAt fun i => lift D (k+1) (R.stage i) (C.label i).walls

def stage (C : Localize.Control D R) (k n : ℕ) := liftAt C k (R.pieces n)

lemma stable (C : Localize.Control D R) (k : ℕ) : Window R.stage (stage C k) := by
  intro a b h i e
  rw [stage,stage,liftAt,applyAt_get,applyAt_get,R.fill.stable a b h i e]

lemma start (C : Localize.Control D R) (k : ℕ) :
    Trial (W ι) R.X R.stage (destination R) (initial ι (stage C k))
      (defect (W ι) R.X ι (stage C k) (target R)) :=
  begin_trial ι (stable C k) R.np (target_closed R)

lemma start_project (h : C.Pass k b f₀) (n : ℕ) :
    project ι R.Index (stage C k n) = R.pieces n := by
  let f := (project ι R.Index).comp (liftAt C k)
  have g : R.pieces n ∈ (f - AddMonoidHom.id _).ker := by
    apply (h.terms n).mem
    rintro _ ⟨i,m,z,_,⟨_,_,u⟩,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    dsimp only [f]
    rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_zero,AddMonoidHom.comp_apply,
      project,liftAt,applyAt_one,applyAt_one,lift_origin u]
  exact sub_eq_zero.mp (AddMonoidHom.mem_ker.mp g)

end HaefligerThurston.Sheets
