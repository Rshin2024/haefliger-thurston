import ChainTags

/-! The two contributions off a shifted generator and the vertically
shifted differential, including the degree-zero case. -/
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


variable {i : (τ.frame (ν,n+1)).index}

include c in
lemma previous (h : i∈(τ.frame (ν,n+1)).kept) :
    let S := Diagram.ladder (τ.path ν)
    Terms (rowAt τ ν D (.shift n i)) (Gauge.cost τ (ν,n))
      (S.includeAt n ((S.arrow n).row i)) := by
  dsimp only
  apply (c.arrow h).change ((Diagram.ladder (τ.path ν)).includeAt n)
  rintro _ ⟨j,m,z,d,⟨u,e,g⟩,rfl⟩
  refine ⟨.level n j,m,z,d,⟨u,e,Paths.Near.self ..,g⟩,?_⟩
  exact place_one (Ladder.Index.level (S:=Diagram.ladder (τ.path ν)) n) j z

include c in
lemma higher (h : i∈(τ.frame (ν,n+1)).kept) :
    let S := Diagram.ladder (τ.path ν)
    Terms (rowAt τ ν D (.shift n i)) (Gauge.cost τ (ν,n+1))
      (S.suspend n ((S.matrix (n+1)).row i)) := by
  dsimp only
  let S := Diagram.ladder (τ.path ν)
  by_cases w : S.height (n+1) i = 0
  · erw [Paths.Left.row_zero (S.matrix (n+1)) i w,map_zero]
    exact Terms.empty
  apply (c.row (c.after n) h).change (S.suspend n)
  rintro _ ⟨j,m,z,d,⟨u,e,g⟩,rfl⟩
  refine ⟨.shift n j,m,z,?_,⟨u,e,Paths.Near.self ..,g⟩,?_⟩
  · change S.height (n+1) j + 1 + m = S.height (n+1) i + 1 - 1
    change S.height (n+1) j + m = S.height (n+1) i - 1 at d
    omega
  exact place_one (Ladder.Index.shift (S:=S) n) j z

include c in
theorem at_shift (h : i∈(τ.frame (ν,n+1)).kept) :
    Terms (rowAt τ ν D (.shift n i)) (priceAt τ ν n)
      ((Diagram.ladder (τ.path ν)).row (.shift n i)) := by
  rw [priceAt]
  refine Terms.sub (Terms.sub (Terms.single ?_) (c.previous h)) (c.higher h)
  exact ⟨.level (n+1) i,0,1,rfl,⟨h,Label.identity _,⟨Nat.le_add_right n 2,le_rfl⟩,D.unit _ _⟩,rfl⟩

end Certificate
end HaefligerThurston.Localize
