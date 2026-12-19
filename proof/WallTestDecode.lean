import WallTestCut

/-! All consecutive cuts of a coefficient simplex. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}


def cutCost (p u v : ℕ) := (p+1)*splitCost p u v

variable {z : Col (I × J) (F × G)}

lemma on_count (f : S.bounded A p r u) (b : T.bounded B p r v)
    (a : S.rooted s) (c : n ≤ p)
    (e : (S.joint T).item (ht h l) k n z) :
    (S.joint T).list (ht h l) (k+r) (n+1) (cutCost p u v) (onImage A B z) := by
  obtain ⟨⟨i,j⟩,_,q,⟨hi,hj⟩,⟨_,⟨U,V,g,w,rfl⟩,o,y,x,rfl⟩,t,rfl⟩ := e
  dsimp only [ht] at t
  rw [onImage,decode,liftAddHom_apply_single,aw_simplex]
  let cost := fun _ : ℕ => splitCost p u v
  have le : (∑ i ∈ Finset.range (q+1), cost i) ≤ cutCost p u v := by
    rw [cutCost]
    simp only [cost,Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Terms.enlarge _ le
  apply cut_count _ _ cost y x
  intro r₁ r₂ l' z₁ c₁ z₂ c₂
  have l₁ : S.item h k (h i+r₁) (single i z₁) := ⟨i,_,_,hi,⟨U,g,c₁⟩,rfl,rfl⟩
  have l₂ : T.item l k (l j+r₂) (single j z₂) := ⟨j,_,_,hj,⟨V,w,c₂⟩,rfl,rfl⟩
  change Terms _ _ (bridge A B (single i (turn F (l j) z₁)) (single j z₂))
  rw [turn_val (entry_degree (C:=S.cloud) ⟨U,g,c₁⟩),sign_column,signed_first]
  have eq : h i+r₁+(l j+r₂)=n := by omega
  have d' := bridge_count f b a l₁ l₂ (eq.le.trans c)
  rw [eq] at d'
  exact d'.signed _

theorem on_many (f : S.bounded A p r u) (b : T.bounded B p r v)
    (a : S.rooted s) (c : n ≤ p)
    (e : (S.joint T).list (ht h l) k n m z) :
    (S.joint T).list (ht h l) (k+r) (n+1) (m*cutCost p u v) (onImage A B z) :=
  e.map _ (fun _ => on_count f b a c)

end Test
end HaefligerThurston.Wall.Tuples
