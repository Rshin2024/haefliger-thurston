import PathsWidth

/-!
# The levelwise polynomial estimate

This version applies to arbitrary finite partial sums. The old
column may be huge away from the selected stage.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Finsupp Refinement Refinement.Tuples Assembly.Prism Assembly.Frame
open scoped Classical

variable {I U K M A : Type} [AddCommGroup M] [Ring A] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R n d b t l : ℕ} {h : I → ℕ} {X : Matrix L h}
  {s : Levels I} {V : I → Set U} {keep : I → Prop}

def levelPrice (n d b c R : ℕ) := d*b^n*cost n c R

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M)

lemma resolve_band (v : Visible X keep) (f : s.Fit V X)
    {u : I →₀ M} (a : u ∈ W.totalGrade h n) (l : ℕ) :
    band (source (s.stage ∘ Vertex.owner)) l 0
      (E.resolve W X Vertex.owner keep (s.plan V h n) u) =
    band (source (s.stage ∘ Vertex.owner)) l 0
      (E.resolve W X Vertex.owner keep (s.plan V h n) (band s.stage l (s.width*n) u)) := by
  ext p
  rw [band_apply,band_apply]
  split
  · rename_i hp
    by_contra ne
    let r := E.resolve W X Vertex.owner keep (s.plan V h n)
    have he : p ∈ (r (u-band s.stage l (s.width*n) u)).support := by
      rw [mem_support_iff,map_sub,Finsupp.sub_apply];exact sub_ne_zero.mpr ne
    obtain ⟨i,hi,q⟩ := E.resolve_nearby W v (Levels.mounted E f n) f.near
      (AddSubgroup.sub_mem _ a (band_grade s.stage l _ a)) he
    have hq := (q p.1 List.mem_cons_self).symm
    have g : source (s.stage ∘ Vertex.owner) p = l := by unfold Near at hp;omega
    change s.stage p.1.owner = l at g
    rw [g] at hq
    exact mem_support_iff.mp hi (by rw [Finsupp.sub_apply,band_apply,ite_eq_left hq,sub_self])
  · rfl

end Alphabet

namespace Price
variable (P : Price E W N R)

theorem level_price (v : Visible X keep) (f : s.Fit V X)
    {u : I →₀ M} (a : u ∈ W.totalGrade h n) (limit : n ≤ N)
    (e : RowCap E X s l (2*(s.width*n)) b) (one : 1 ≤ b)
    (w : Terms (P.input h n) d (band s.stage l (s.width*n) u)) :
    Terms (P.Token E.wt n) (levelPrice n d b (s.rho (l+4*(s.width*n))) R)
      (band (source (s.stage ∘ Vertex.owner)) l 0
        (E.resolve W X Vertex.owner keep (s.plan V h n) u)) := by
  rw [E.resolve_band W v f a]
  apply band_tokens
  rw [two_mul] at e
  have near := band_near s.stage l (s.width*n) u
  apply P.resolve_price keep f limit e one w near
  intro i hi
  have b := near i hi
  unfold Near at b
  exact s.grows (by omega)

end Price

end HaefligerThurston.Paths
