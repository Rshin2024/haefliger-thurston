import TransportCore.WallSlice

/-! Degreewise linear cost after the two changes of algebra. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Pool
namespace Cluster
variable {Q : Menu P} {B : Labels h p} {C : Cluster G} {z : I →₀ Normal G}
    {m : ℕ} {X : Matrix (shape G) h} {v : X.Filler}

theorem linear_boundary (d : (C.pool Q).rows B X.row r)
    (a : Terms (items Q C B k n) m z) :
    Terms (items Q C B (k+r+3) (n-1)) (m * P.w (k+r+3)) (X.d z) := by
  apply a.map
  rintro y ⟨e,g⟩
  exact slice_terms (total_safe d ((Terms.single e).enlarge (P.one _))) (X.grade g)

theorem linear_primitive (f : (C.pool Q).fast B X v j) (e : n < p)
    (a : Terms (items Q C B k n) m z) :
    Terms (items Q C B (k+j) (n+1)) (m * P.w (k+j)) (v.value n z) := by
  apply a.map
  rintro y ⟨d,g⟩
  exact slice_terms (f n e _ _ g ((Terms.single d).enlarge (P.one _))) (v.fits n y g)

end Cluster
open Cluster
variable {H m : ℕ} {ω : F → G} {σ : G → F} {D : Cluster F} {C : Cluster G}
    {W : Cluster (F × G)} {B : Labels h p} {Y : Matrix (shape F) h} {u : Y.Filler}

theorem linear_transfer
    (a : W.Graph D (MonoidHom.fst _ _) (fun x => (x,ω x)))
    (b : W.Graph C (MonoidHom.snd _ _) (fun y => (σ y,y)))
    (d : (D.pool (poly H)).rows B Y.row r)
    (f : (D.pool (poly H)).fast B Y u j)
    (e : n < p) {z : I →₀ Normal G} (g : Terms (items (poly H) C B k n) m z) :
    Terms (items (poly H) C B (k+rowCost r p+3) (n-1)) (m * allowance H (k+rowCost r p+3))
        ((transfer ω Y).d z) ∧
    Terms (items (poly H) C B (k+fillCost r j p) (n+1)) (m * allowance H (k+fillCost r j p))
        ((transfer_fill ω Y σ u).value n z) := by
  obtain ⟨x,y⟩ := transfer_bound a b d f
  exact ⟨linear_boundary x g,linear_primitive y e g⟩

end FiniteOrderTools.Wall.Tuples
