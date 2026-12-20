import TransportCore.WallPolynomial

/-! The comparison homotopy can be made directly in the ambient tuple
space. Its depth is the chain degree, independent of the number of factors. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


lemma count_faces (l : List X) :
    Terms (fun z => ∃ t, Face l t ∧ z = word t) l.length (faces l) := by
  induction l with
  | nil => exact Terms.zero
  | cons x xs ih =>
    rw [faces_cons,List.length_cons,add_comm]
    apply Terms.sub (Terms.single ⟨xs,.drop _ _,rfl⟩)
    apply ih.change
    rintro _ ⟨t,h,rfl⟩
    exact ⟨_,.keep x h,prepend_word _ _⟩

lemma d_limited {S : Set X} {a : Normal X} (u : atom S (n+1) a) :
    Limited S n (n+2) (d X a) := by
  obtain ⟨l,h,g,rfl⟩ := u
  rw [simplex,d_q,boundary_word,←h]
  apply (count_faces l).change
  rintro _ ⟨t,p,rfl⟩
  exact ⟨t,by have := p.length;omega,fun _ b => g _ (p.mem b),rfl⟩

namespace Projector
variable (F : Projector X)

def remainder (H : Normal X →+ Normal X) :=
  (AddMonoidHom.id _) - F.p - H.comp (d X)

def adjust : ℕ → Normal X →+ Normal X
  | 0 => 0
  | n+1 => conify (F.remainder (adjust n))

lemma remainder_eq (H : Normal X →+ Normal X) (a : Normal X) :
    F.remainder H a = a - F.p a - H (d X a) := rfl

lemma adjust_zero (a : Normal X) : F.adjust 0 a = 0 := rfl

lemma adjust_eps (a : Normal X) (n : ℕ) : eps X (F.adjust n a) = 0 := by
  cases n with
  | zero => rw [adjust_zero,map_zero]
  | succ n => rw [adjust,eps_conify]

lemma remainder_eps (a : Normal X) (n : ℕ) : eps X (F.remainder (F.adjust n) a) = 0 := by
  rw [remainder_eq,map_sub,map_sub,F.augment,F.adjust_eps,sub_self,sub_zero]

theorem homotopy {a : Normal X} (h : a ∈ level X n) :
    d X (F.adjust (n+1) a) + F.adjust n (d X a) = a - F.p a := by
  induction n generalizing a with
  | zero =>
    rw [adjust.eq_2]
    rw [conify_contraction _ a _ (fun v => F.remainder_eps v 0) h,F.remainder_eq,sub_add_cancel]
    intro v hv
    simp only [remainder_eq,map_sub,F.chain,d_bottom hv,map_zero,sub_zero,sub_self]
  | succ n ih =>
    rw [adjust.eq_2]
    rw [conify_contraction _ a _ (fun v => F.remainder_eps v (n+1)) h,
      F.remainder_eq,sub_add_cancel]
    intro v hv
    have e := ih (d_level hv)
    rw [d_sq,map_zero,add_zero] at e
    rw [remainder_eq,map_sub,map_sub,F.chain,e,sub_self]

end Projector
end FiniteOrderTools.Refinement.Tuples
