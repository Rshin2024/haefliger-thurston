import DevelopmentRecipe

/-! The actual flatness equation charges only two factors.
Consequently it survives on every matrix of controlled arrows. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

open Wall Finsupp
variable {h : I → ℕ} {A : Wall.Matrix (shape (Graph.act ι)) h}

def column : (I →₀ Original ι) →+ (I →₀ Raised ι) := diag fun _ => lift ι

lemma entry (v : I →₀ Original ι) (i : I) :
    column v i = lift ι (v i) := diag_coeff _ _ _

lemma singleton (i : I) (x : Original ι) :
    column (single i x) = single i (lift ι x) := diag_single _ _ _

def Controlled (A : Wall.Matrix (shape (Graph.act ι)) h) := ∀ i j, A.row i j ∈ controlled ι

lemma multiply_column {x : Original ι} (k : x ∈ controlled ι) {v : I →₀ Original ι}
    (e : ∀ i, v i ∈ controlled ι) :
    column (Wall.act x v) = Wall.act (lift ι x) (column v) := by
  ext i
  rw [entry,act_coeff,act_coeff,entry,multiply (e _) k]

lemma flat (e : Controlled A) (i : I) :
    total (Diagram.ring (principal ι)) h (fun j => column (A.row j)) (column (A.row i)) = 0 := by
  let T := total (Diagram.ring (principal ι)) h (fun j => column (A.row j))
  let S := total (Diagram.ring (Graph.act ι)) h A.row
  have eq : column (S (A.row i)) = T (column (A.row i)) := by
    apply column_eq (column.comp S) (T.comp column)
    intro j _
    dsimp only [AddMonoidHom.comp_apply,T,S]
    rw [total_single,map_add,singleton,multiply_column (e _ _) (e _),singleton,total_single,
      sign_natural]
    exact congrArg (fun z => single j (sign _ (h j) z) +
      Wall.act (lift ι (A.row i j)) (column (A.row j))) (differential _)
  exact eq.symm.trans ((congrArg column (A.flat i)).trans (map_zero _))

def matrix (e : Controlled A) : Wall.Matrix (shape (principal ι)) h where
  row i := column (A.row i)
  small i := diag_low _ (A.small i)
  homogeneous i := diag_graded (fun _ _ _ d => grade d) (A.homogeneous i)
  flat := flat e

end HaefligerThurston.Development
