import WallCorrection

/-! Transport of the coefficient projector through a bijection of sets. -/
noncomputable section
namespace HaefligerThurston.Refinement.Tuples
variable {X Y Z V : Type} {n m k : ℕ}


lemma induce_back (f : X ≃ Y) (x : Normal X) :
    induced f.symm (induced f x) = x := by
  rw [induced_comp,show (f.symm : Y → X) ∘ f = id from funext f.symm_apply_apply,induced_id]

lemma induce_forth (f : X ≃ Y) (y : Normal Y) :
    induced f (induced f.symm y) = y := induce_back f.symm y

lemma induced_limited {x : Normal X} {S : Set X} {T : Set Y} {f : X → Y}
    (a : ∀ t ∈ S, f t ∈ T) (c : Limited S n k x) : Limited T n k (induced f x) := by
  apply c.change
  rintro _ ⟨l,e,g,rfl⟩
  rw [induced_simplex]
  refine ⟨_,by rw [List.length_map,e],?_,rfl⟩
  intro y hy
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp hy
  exact a z (g z h)

namespace Projector
variable (P : Projector Y) (f : X ≃ Y)

def pull : Projector X where
  p := (induced f.symm).comp (P.p.comp (induced f))
  chain x := by simp only [AddMonoidHom.comp_apply,induced_chain,P.chain]
  point x := by
    simp only [AddMonoidHom.comp_apply,induced_simplex,List.map_singleton,P.point,
      Equiv.symm_apply_apply]
  deg h := induced_level _ (P.deg (induced_level _ h))
  square x := by simp only [AddMonoidHom.comp_apply,induce_forth,P.square]

lemma pull_val (x : Normal X) : (P.pull f).p x = induced f.symm (P.p (induced f x)) := rfl

lemma respects_pull : (P.pull f).Respects P f :=
  fun _ => induce_forth f _

variable {P}

lemma Respects.K {Q : Projector X} {g : X → Y} (c : Q.Respects P g) (x : Normal X) :
    induced g (Q.K x) = P.K (induced g x) := by
  induction x using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init u us =>
    have h := gen_degree u us
    rw [K_val _ h,K_val _ (induced_level g h),correct_eq,correct_eq,c.homotopy,map_sub,c]

lemma Controlled.pull {S : Set X} {T : Set Y} (c : P.Controlled T n)
    (a : ∀ x ∈ S, f x ∈ T) (b : ∀ y ∈ T, f.symm y ∈ S) :
    (P.pull f).Controlled S n := by
  intro m x h
  exact induced_limited b (c _ _ (show atom T m (induced f x) from by
    obtain ⟨l,e,w,rfl⟩ := h
    rw [induced_simplex]
    refine ⟨_,by rw [List.length_map,e],?_,rfl⟩
    intro y g
    obtain ⟨z,r,rfl⟩ := List.mem_map.mp g
    exact a z (w z r)))

end Projector
end HaefligerThurston.Refinement.Tuples
