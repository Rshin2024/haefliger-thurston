import TransportCore.WallProjector

/-! Exact polynomial dependence on the number of factors. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


namespace Projector
variable {F : Projector X} {G : Projector Y} {S : Set X} {T : Set Y}

def Controlled (F : Projector X) (S : Set X) (m : ℕ) :=
  ∀ n a, atom S n a → Limited S n (m^n) (F.p a)

lemma unit_control (S : Set X) : Controlled (unit X) S 1 := by
  intro n a ha
  rw [one_pow]
  exact Terms.single ha

lemma Controlled.join (h : Controlled F S n) (u : Controlled G T m) :
    Controlled (F.join G) (S ×ˢ T) (n+m) := by
  rintro k _ ⟨l,e,hl,rfl⟩
  change Terms _ _ (aw _ (simplex l))
  rw [aw_simplex,add_pow]
  apply cut_count _ l _ e hl
  intro i j he a ha b hb
  have t := limited_pair (h _ a ha) (u _ b hb)
  rw [←he,Nat.add_sub_cancel_left,Nat.cast_id,mul_assoc]
  exact t

lemma Controlled.many {z : Normal X} (h : Controlled F S n)
    (a : Limited S k m z) : Limited S k (m*n^k) (F.p z) := a.map _ (h _)

lemma Controlled.support {z : Normal X} (h : Controlled F S n)
    (a : z ∈ supported S k) : F.p z ∈ supported S k := by
  apply map_of_span _ a
  intro v hv
  exact (h _ _ hv).mem _ (fun _ hx => AddSubgroup.subset_closure hx)

end Projector
end FiniteOrderTools.Refinement.Tuples
