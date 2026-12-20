import TransportCore.WallPolynomialPrice

/-! Uniform polynomial transfer from one normalized tuple algebra to
another. The two vertex functions can be arbitrary and independent. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Pool
variable {H : ℕ} {ω : F → G} {σ : G → F} {D : Cluster F} {C : Cluster G}
    {W : Cluster (F × G)} {B : Labels h p} {Y : Matrix (shape F) h} {u : Y.Filler}

def rowCost (r p : ℕ) := stageCost r (p+1) + 1
def fillCost (r j p : ℕ) :=
  let a := stageCost r (p+1)
  downCost a (upCost a j p) p

theorem transfer_bound
    (a : W.Graph D (MonoidHom.fst _ _) (fun x => (x,ω x)))
    (b : W.Graph C (MonoidHom.snd _ _) (fun y => (σ y,y)))
    (d : (D.pool (poly H)).rows B Y.row r)
    (f : (D.pool (poly H)).fast B Y u j) :
    (C.pool (poly H)).rows B (transfer ω Y).row (rowCost r p) ∧
    (C.pool (poly H)).fast B (transfer ω Y) (transfer_fill ω Y σ u) (fillCost r j p) := by
  have l : Cover (left ω) (W.pool (poly H)) (D.pool (poly H)) :=
    a.covers (fun _ => rfl) _
  have c : Cover (right σ) (W.pool (poly H)) (C.pool (poly H)) :=
    b.covers (fun _ => rfl) _
  have v : (W.pool (poly H)).rows B (intermediate ω Y).row (stageCost r (p+1)) :=
    l.lift_rows d
  exact ⟨c.send_rows v,c.down_fast ((intermediate ω Y).changed _) v
    (l.up_fast (intermediate_port ω Y) v f)⟩

end FiniteOrderTools.Wall.Tuples
