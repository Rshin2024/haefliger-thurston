import GermStringsDiagram

/-!
# Fat realizations in adjacent coordinates

A degreewise homeomorphism preserving faces gives mutually inverse
continuous maps on the actual quotient of the coproduct of simplices.
No separation or compactness assertion about the germ space is used.
-/

noncomputable section
namespace HaefligerThurston.Geometric
open scoped Topology
namespace Nerve

variable {k m : ℕ}

open Hur (S)

structure Alignment (D D' : Diagram) where
  level : ∀ j, D.obj j ≃ₜ D'.obj j
  commutes : ∀ j i a, level j (D.face j i a) = D'.face j i (level (j+1) a)

namespace Alignment
variable {D D' H H' : Diagram} (e : Alignment D D')

def forward : Diagram.Transform D D' where
  app j := ⟨e.level j,(e.level j).continuous⟩
  respects := e.commutes

def backward : Diagram.Transform D' D where
  app j := ⟨(e.level j).symm,(e.level j).symm.continuous⟩
  respects j i a := by
    change (e.level j).symm (D'.face j i a) = D.face j i ((e.level (j+1)).symm a)
    apply (e.level j).injective
    rw [Homeomorph.apply_symm_apply,e.commutes,Homeomorph.apply_symm_apply]

def realized : D.Space ≃ₜ D'.Space where
  toFun := e.forward.realize
  invFun := e.backward.realize
  left_inv z := by
    induction z using Quot.inductionOn with
    | _ p =>
      obtain ⟨j,t,x⟩ := p
      exact congrArg (D.cell t) ((e.level j).symm_apply_apply x)
  right_inv z := by
    induction z using Quot.inductionOn with
    | _ p =>
      obtain ⟨j,t,x⟩ := p
      exact congrArg (D'.cell t) ((e.level j).apply_symm_apply x)
  continuous_toFun := e.forward.realize.continuous
  continuous_invFun := e.backward.realize.continuous

lemma realized_cell (t : S k) (x : D.obj k) :
    e.realized (D.cell t x) = D'.cell t (e.level k x) := rfl

lemma realized_point (x : D.obj 0) :
    e.realized (D.point x) = D'.point (e.level 0 x) := rfl

lemma square (u : Alignment H H') (f : D.Transform H) (g : D'.Transform H')
    (a : ∀ k x, u.level k (f.app k x) = g.app k (e.level k x)) (z : D.Space) :
    u.realized (f.realize z) = g.realize (e.realized z) := by
  induction z using Quot.inductionOn with
  | _ p =>
    obtain ⟨j,t,x⟩ := p
    exact congrArg (H'.cell t) (a j x)

end Alignment

def germAlignment (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Alignment (gamma E) (composable E) where
  level := germHomeo E
  commutes _ p x := (pathFace_edges p x).symm

def groupAlignment (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Alignment (bar G) (powers G) where
  level := groupHomeo G
  commutes _ p x := (groupFace_edges p x).symm

def germRealization (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (gamma E).Space ≃ₜ (composable E).Space := (germAlignment E).realized

def groupRealization (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (bar G).Space ≃ₜ (powers G).Space := (groupAlignment G).realized

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normal_realization (z : (gamma E).Space) :
    groupRealization (Geometric.GL E) ((normal E).realize z) =
      (adjacentNormal E).realize (germRealization E z) :=
  (germAlignment E).square (groupAlignment (Geometric.GL E))
    (normal E) (adjacentNormal E) (fun _ x => normal_coordinates x) z

end Nerve
end HaefligerThurston.Geometric
