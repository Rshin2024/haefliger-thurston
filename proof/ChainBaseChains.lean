import ChainBaseRows

/-! The signed count of the actual initial telescoping chains,
including the end correction at the current time level. -/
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

variable {x : Normal (Actual ι)} (e : Diagram.BoundsInLimit (τ.path ν) x)


lemma first (w : n<m) :
    let S := Diagram.ladder (τ.path ν)
    Terms (c.counts e m) (Gauge.cost τ (ν,n)) (S.includeAt n
      (Diagram.project _ _ ((Diagram.records (τ.path ν)).link n))) := by
  dsimp only
  apply (c.link n).change (((Diagram.ladder (τ.path ν)).includeAt n).comp (Diagram.project _ _))
  rintro _ ⟨i,d,y,g,h,rfl⟩
  erw [AddMonoidHom.comp_apply,Diagram.project_single,Ladder.includeAt,place_one]
  exact c.atomic e w g h

lemma second (w : n<m) :
    let S := Diagram.ladder (τ.path ν)
    Terms (c.counts e m) (Gauge.cost τ (ν,n+1)) (S.suspend n
      (Diagram.project _ _ ((Diagram.records (τ.path ν)).cycle (n+1)))) := by
  dsimp only
  apply (c.cycle n).change (((Diagram.ladder (τ.path ν)).suspend n).comp (Diagram.project _ _))
  rintro _ ⟨i,d,y,g,h,rfl⟩
  erw [AddMonoidHom.comp_apply,Diagram.project_single,Ladder.suspend,place_one]
  exact c.suspended e w g h

lemma step_cost (w : n<m) :
    Terms (c.counts e m) (priceAt τ ν n)
      (Diagram.project _ _ ((Diagram.records (τ.path ν)).term n)) := by
  rw [Relations.term,map_sub,Ladder.includeAt,Ladder.suspend,place_project,place_project]
  exact ((c.first e w).sub (c.second e w)).enlarge (by unfold priceAt;omega)

lemma cumulative (w : n≤m) :
    Terms (c.counts e m) (∑ j ∈ Finset.range n, priceAt τ ν j)
      ((Diagram.records (τ.path ν)).verticalSum n) := by
  induction n with
  | zero =>
    rw [Relations.verticalSum,Relations.trunc,Finset.range_zero,Finset.sum_empty,Finset.sum_empty,map_zero]
    exact Terms.empty
  | succ n ih =>
    rw [Relations.verticalSum,Relations.trunc_succ,map_add,Finset.sum_range_succ]
    exact (ih (by omega)).add (c.step_cost e w)

theorem start (b₀ : ℕ)
    (u : Terms (D.good 0 0 (primaryWalls ι Q.d) Q.d) b₀
      (Diagram.orbit _ ((Diagram.Torus.style ι).lift x))) :
    (c.control e).Pass 0 b₀ (totalPrice τ ν) := by
  refine ⟨Nat.zero_le _,c.beginning e,u,?_⟩
  intro m
  apply (c.cumulative e (le_refl m)).enlarge
  rw [totalPrice,Finset.sum_range_succ _ m]
  exact Nat.le_add_right ..

end Certificate
end HaefligerThurston.Localize
