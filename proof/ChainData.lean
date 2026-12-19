import ChainInherit

/-! Identification of all four coefficient families at their exact
total degrees and on their retained indices. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

namespace Certificate
variable (c : Certificate τ ν D)

include c in
lemma row {k n : ℕ} (h : ∀ V, Diagram.Accept τ (ν,k) V (c.chart n V).cluster)
    {i : (τ.frame (ν,k)).index} (u : i∈(τ.frame (ν,k)).kept) :
    Terms (Cut.entry (τ.frame (ν,k)).h (passes (Q:=Q) D n
      (plain Q.d (τ.frame (ν,k)) i) (τ.frame (ν,k))) ((τ.frame (ν,k)).h i-1))
        (Gauge.cost τ (ν,k)) (((Diagram.ladder (τ.path ν)).matrix k).row i) := by
  apply c.inherited (s:=plain Q.d _ i) (fun _ => rfl) _ (((Diagram.ladder _).matrix k).homogeneous i)
  intro V v
  exact Diagram.controlled_row _ (h V) ⟨u,v⟩

include c in
lemma arrow {i : (τ.frame (ν,n+1)).index} (u : i∈(τ.frame (ν,n+1)).kept) :
    Terms (Cut.entry (τ.frame (ν,n)).h (passes (Q:=Q) D n
      (plain Q.d (τ.frame (ν,n+1)) i) (τ.frame (ν,n))) ((τ.frame (ν,n+1)).h i))
        (Gauge.cost τ (ν,n)) (((Diagram.ladder (τ.path ν)).arrow n).row i) := by
  apply c.inherited (s:=plain Q.d _ i) (fun _ => rfl) _ (((Diagram.ladder _).arrow n).deg i)
  intro V v
  exact Diagram.controlled_arrow _ (c.ok n V) (c.after n V) ⟨u,v⟩

def verticalTest (D : Gate ι Q.d t) (n : ℕ) (f : Frame ι) (i : f.index) (m : ℕ)
    (x : Gauge.Tag ι) := i∈f.kept ∧ 0<m ∧ D.moves n ∅ m x

include c in
lemma cycle (n : ℕ) :
    Terms (Cut.entry (τ.frame (ν,n+1)).h (verticalTest (Q:=Q) D n (τ.frame (ν,n+1))) Q.d)
      (Gauge.cost τ (ν,n+1)) ((Diagram.records (τ.path ν)).cycle (n+1)) := by
  let f := Diagram.records (τ.path ν)
  have h : c.budget n ∅ (n+1) (Diagram.labels (τ.frame (ν,n+1)) ∅) (f.cycle (n+1)) :=
    Diagram.controlled_cycle _ (c.after n ∅)
  apply (c.exact_input h (f.cycle_degree _) (f.cycle_low _)).relax
  rintro _ ⟨i,m,z,e,⟨u,l,v⟩,rfl⟩
  exact ⟨i,m,z,e,⟨l.1,by omega,v⟩,rfl⟩

include c in
lemma link (n : ℕ) :
    Terms (Cut.entry (τ.frame (ν,n)).h (verticalTest (Q:=Q) D n (τ.frame (ν,n))) (Q.d+1))
      (Gauge.cost τ (ν,n)) ((Diagram.records (τ.path ν)).link n) := by
  let f := Diagram.records (τ.path ν)
  have h : c.budget n ∅ n (Diagram.labels (τ.frame (ν,n)) ∅) (f.link n) :=
    Diagram.controlled_link _ (c.ok n ∅) (c.after n ∅)
  apply (c.exact_input h (f.link_degree _) (f.link_low _)).relax
  rintro _ ⟨i,m,z,e,⟨u,l,v⟩,rfl⟩
  exact ⟨i,m,z,e,⟨l.1,by omega,v⟩,rfl⟩

end Certificate
end HaefligerThurston.Localize
